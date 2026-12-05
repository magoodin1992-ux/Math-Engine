"""PR-006: Untrusted Unified Mathematical DSL Parser & Auto-Router.

Strict solver/checker separation:
  - This module is ONLY an untrusted frontend compiler.
  - It parses clean human/LLM mathematical strings (zero eval/exec, zero floats)
    into canonical v2.0 typed tasks and dispatches them through `MathEngine.solve()`,
    where every proof is independently verified by its own fail-closed v0 checker
    and optionally discharged by the live Lean 4.37.0-rc1 Core kernel.

Supported DSL forms:
  - Real QE (CAD):
      "forall x, y in R: x^2 + y^2 >= 2*x*y"
      "exists x in R: x^3 - 2 = 0 & x > 1"
  - Integer Presburger (O(witness)):
      "forall x, z in Z: (0 <= x & x <= 100 & 0 <= z & z <= 100) -> exists y in Z: (2*y >= x & 3*y >= z & 2*y <= x + z + 60 & 5 | y)"
      "exists x, y in Z: 6 | (4*x + 6*y - 7)"
  - Automated SOS / Positivstellensatz:
      "sos: 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 >= 0"
      "refute_sos: 1 - x^2 - y^2 >= 0 & x + y - 2 >= 0"
  - Validated Definite Integrals (Taylor Models):
      "integrate 1/(1 + t^2) on [0, 1] prec 192 deg 28 pieces 16"
      "integrate exp(-t^2) on [0, 1]"
  - Validated ODE IVPs (Taylor Models, scalar & vector):
      "ode y' = t + y^2, y(0) = 0 on [0, 1]"
      "ode y1' = y2, y2' = -y1, y1(0) = 1, y2(0) = 0 on [0, 1]"
  - Pillar B Arbitrary-Precision Balls:
      "exp(10) prec 256"
      "banana_period(5, 1/30) prec 256"
  - Pillar A Ideal Membership:
      "ideal_member y^3 - z^2 in <x^2 - y, x^3 - z>"
"""
from __future__ import annotations
from fractions import Fraction
import json
import re

from math_memory_guard import require_ram
from . import fast_kernel_bridge as fkb
from . import presburger_witness_bridge as pwb
from . import pillar_a_ext_bridge as pae
from . import taylor_model_bridge as tmb
from . import lean4_v2_bridge as l4
from . import sturm_roots_solver as sturm_s
from . import lattice_lll_solver as lll_s
from . import recurrence_gf_solver as rec_s
from . import spectral_graph_solver as sg_s
from . import countermodel_hunt_solver as cm_s

TASK = 'MATH_ENGINE_DSL_SOLVE_TASK_V1'
RESULT = 'MATH_ENGINE_DSL_SOLVE_RESULT_V1'


class DslParseError(ValueError):
    pass


# ---------------------------------------------------------------------------
# Tokenizer (zero floats; exact ints & identifiers)
# ---------------------------------------------------------------------------

_TOKEN_RE = re.compile(
    r'\s*(?:(->|<=|>=|!=|==|\|\||&&|[()\[\]<>,:+\-*/^&|~=!\'])|([0-9]+)|([A-Za-z_][A-Za-z0-9_]*))'
)


def _tokenize(src: str):
    if type(src) is not str or not src.strip() or len(src) > 8192:
        raise DslParseError('DSL_INPUT_LENGTH_OR_TYPE')
    tokens = []
    pos = 0
    n = len(src)
    while pos < n:
        if src[pos].isspace():
            pos += 1
            continue
        m = _TOKEN_RE.match(src, pos)
        if not m:
            raise DslParseError(f'DSL_UNEXPECTED_CHAR:{src[pos:pos+12]!r}')
        sym, num, ident = m.groups()
        if sym is not None:
            tokens.append(('SYM', sym))
        elif num is not None:
            tokens.append(('INT', int(num)))
        else:
            tokens.append(('ID', ident))
        pos = m.end()
    tokens.append(('EOF', None))
    return tokens


class _Parser:
    def __init__(self, tokens):
        self.tokens = tokens
        self.pos = 0

    def peek(self, offset=0):
        idx = self.pos + offset
        return self.tokens[idx] if idx < len(self.tokens) else ('EOF', None)

    def eat(self, kind=None, val=None):
        tk = self.peek()
        if kind is not None and tk[0] != kind:
            raise DslParseError(f'DSL_EXPECTED_{kind}_GOT_{tk}')
        if val is not None and tk[1] != val:
            raise DslParseError(f'DSL_EXPECTED_{val}_GOT_{tk}')
        self.pos += 1
        return tk

    def match(self, kind, val=None):
        tk = self.peek()
        if tk[0] == kind and (val is None or tk[1] == val):
            self.pos += 1
            return True
        return False

    # --- Generic Expression AST ---
    def parse_expr(self):
        return self.parse_add()

    def parse_add(self):
        left = self.parse_mul()
        while True:
            if self.match('SYM', '+'):
                left = ('add', left, self.parse_mul())
            elif self.match('SYM', '-'):
                left = ('sub', left, self.parse_mul())
            else:
                break
        return left

    def parse_mul(self):
        left = self.parse_unary()
        while True:
            if self.match('SYM', '*'):
                left = ('mul', left, self.parse_unary())
            elif self.match('SYM', '/'):
                left = ('div', left, self.parse_unary())
            else:
                break
        return left

    def parse_unary(self):
        if self.match('SYM', '-'):
            return ('neg', self.parse_unary())
        if self.match('SYM', '+'):
            return self.parse_unary()
        return self.parse_pow()

    def parse_pow(self):
        base = self.parse_primary()
        if self.match('SYM', '^'):
            exp = self.parse_unary()
            return ('pow', base, exp)
        return base

    def parse_primary(self):
        tk = self.peek()
        if tk[0] == 'INT':
            self.pos += 1
            return ('int', tk[1])
        if tk[0] == 'ID':
            self.pos += 1
            if self.match('SYM', '('):
                arg = self.parse_expr()
                self.eat('SYM', ')')
                return ('call', tk[1], arg)
            return ('var', tk[1])
        if self.match('SYM', '('):
            e = self.parse_expr()
            self.eat('SYM', ')')
            return e
        raise DslParseError(f'DSL_UNEXPECTED_EXPR_TOKEN:{tk}')

    # --- Quantified Logical Formula AST ---
    def parse_formula(self):
        return self.parse_implies()

    def parse_implies(self):
        left = self.parse_or()
        if self.match('SYM', '->'):
            return ('implies', left, self.parse_implies())
        return left

    def parse_or(self):
        args = [self.parse_and()]
        while self.match('SYM', '||') or (self.peek() == ('ID', 'or') and self.match('ID', 'or')):
            args.append(self.parse_and())
        return args[0] if len(args) == 1 else ('or', args)

    def parse_and(self):
        args = [self.parse_not()]
        while self.match('SYM', '&') or self.match('SYM', '&&') or (
            self.peek() == ('ID', 'and') and self.match('ID', 'and')
        ):
            args.append(self.parse_not())
        return args[0] if len(args) == 1 else ('and', args)

    def parse_not(self):
        if self.match('SYM', '~') or self.match('SYM', '!') or (
            self.peek() == ('ID', 'not') and self.match('ID', 'not')
        ):
            return ('not', self.parse_not())
        tk = self.peek()
        if tk[0] == 'ID' and tk[1] in ('forall', 'exists'):
            q = tk[1]
            self.pos += 1
            vlist = [self.eat('ID')[1]]
            while self.match('SYM', ','):
                vlist.append(self.eat('ID')[1])
            dom = None
            if self.match('ID', 'in'):
                dom = self.eat('ID')[1]
                if dom not in ('R', 'Z'):
                    raise DslParseError('DSL_UNSUPPORTED_DOMAIN:' + dom)
            self.eat('SYM', ':')
            body = self.parse_formula()
            for v in reversed(vlist):
                body = (q, v, dom, body)
            return body
        if self.match('SYM', '('):
            # Could be parenthesized formula OR parenthesized arithmetic expr starting an atom!
            saved = self.pos - 1
            try:
                f = self.parse_formula()
                self.eat('SYM', ')')
                # If followed by an arithmetic/relational operator, backtrack and parse as atom!
                nxt = self.peek()
                if nxt[0] == 'SYM' and nxt[1] in ('+', '-', '*', '/', '^', '<', '<=', '>', '>=', '=', '==', '!=', '|'):
                    raise DslParseError('BACKTRACK_ATOM')
                return f
            except DslParseError:
                self.pos = saved
                return self.parse_atom()
        return self.parse_atom()

    def parse_atom(self):
        tk = self.peek()
        if tk == ('ID', 'true'):
            self.pos += 1
            return ('true',)
        if tk == ('ID', 'false'):
            self.pos += 1
            return ('false',)
        lhs = self.parse_expr()
        op_tk = self.peek()
        if op_tk[0] == 'SYM' and op_tk[1] in ('<', '<=', '>', '>=', '=', '==', '!=', '|'):
            self.pos += 1
            rhs = self.parse_expr()
            op = '=' if op_tk[1] == '==' else op_tk[1]
            return ('atom', op, lhs, rhs)
        raise DslParseError(f'DSL_EXPECTED_RELATION_GOT:{op_tk}')


# ---------------------------------------------------------------------------
# Exact Expression Converters (Rational, Linear Z, Multivariate Poly, TM Expr)
# ---------------------------------------------------------------------------

def _eval_rat(expr) -> Fraction:
    op = expr[0]
    if op == 'int':
        return Fraction(expr[1])
    if op == 'neg':
        return -_eval_rat(expr[1])
    if op == 'add':
        return _eval_rat(expr[1]) + _eval_rat(expr[2])
    if op == 'sub':
        return _eval_rat(expr[1]) - _eval_rat(expr[2])
    if op == 'mul':
        return _eval_rat(expr[1]) * _eval_rat(expr[2])
    if op == 'div':
        b = _eval_rat(expr[2])
        if b == 0:
            raise DslParseError('DSL_ZERO_DIV')
        return _eval_rat(expr[1]) / b
    if op == 'pow':
        e = _eval_rat(expr[2])
        if e.denominator != 1:
            raise DslParseError('DSL_NONINT_EXP')
        return _eval_rat(expr[1]) ** e.numerator
    raise DslParseError('DSL_NOT_CONSTANT_RATIONAL:' + str(expr))


def _expr_vars(expr, out: set):
    op = expr[0]
    if op == 'var':
        out.add(expr[1])
    elif op in ('neg',):
        _expr_vars(expr[1], out)
    elif op in ('add', 'sub', 'mul', 'div', 'pow'):
        _expr_vars(expr[1], out)
        _expr_vars(expr[2], out)
    elif op == 'call':
        _expr_vars(expr[2], out)


def _expr_to_mpoly(expr, var_index: dict) -> dict:
    """Convert polynomial expression AST to exact sparse dict[tuple[int,...], Fraction]."""
    n = len(var_index)
    zero_exp = (0,) * n

    def add(a, b, sign=1):
        out = dict(a)
        for e, c in b.items():
            nv = out.get(e, Fraction(0)) + c * sign
            if nv == 0:
                out.pop(e, None)
            else:
                out[e] = nv
        return out

    def mul(a, b):
        out = {}
        for ea, ca in a.items():
            for eb, cb in b.items():
                e = tuple(x + y for x, y in zip(ea, eb))
                nv = out.get(e, Fraction(0)) + ca * cb
                if nv == 0:
                    out.pop(e, None)
                else:
                    out[e] = nv
        return out

    op = expr[0]
    if op == 'int':
        return {zero_exp: Fraction(expr[1])} if expr[1] != 0 else {}
    if op == 'var':
        if expr[1] not in var_index:
            raise DslParseError('DSL_UNKNOWN_VAR:' + expr[1])
        e = [0] * n
        e[var_index[expr[1]]] = 1
        return {tuple(e): Fraction(1)}
    if op == 'neg':
        return {e: -c for e, c in _expr_to_mpoly(expr[1], var_index).items()}
    if op == 'add':
        return add(_expr_to_mpoly(expr[1], var_index), _expr_to_mpoly(expr[2], var_index), 1)
    if op == 'sub':
        return add(_expr_to_mpoly(expr[1], var_index), _expr_to_mpoly(expr[2], var_index), -1)
    if op == 'mul':
        return mul(_expr_to_mpoly(expr[1], var_index), _expr_to_mpoly(expr[2], var_index))
    if op == 'div':
        den = _eval_rat(expr[2])
        if den == 0:
            raise DslParseError('DSL_POLY_ZERO_DIV')
        return {e: c / den for e, c in _expr_to_mpoly(expr[1], var_index).items()}
    if op == 'pow':
        k = _eval_rat(expr[2])
        if k.denominator != 1 or k.numerator < 0 or k.numerator > 20:
            raise DslParseError('DSL_POLY_POW_RANGE')
        base = _expr_to_mpoly(expr[1], var_index)
        res = {zero_exp: Fraction(1)}
        for _ in range(k.numerator):
            res = mul(res, base)
        return res
    raise DslParseError('DSL_NON_POLYNOMIAL_EXPR:' + str(op))


def _mpoly_to_json(p: dict):
    return [
        {'exp': list(e), 'coeff': [c.numerator, c.denominator]}
        for e, c in sorted(p.items())
    ]


def _expr_to_lin_z(expr) -> tuple[int, dict]:
    """Convert linear integer expression to (const: int, coeffs: dict[str, int])."""
    op = expr[0]
    if op == 'int':
        return expr[1], {}
    if op == 'var':
        return 0, {expr[1]: 1}
    if op == 'neg':
        c, d = _expr_to_lin_z(expr[1])
        return -c, {k: -v for k, v in d.items()}
    if op in ('add', 'sub'):
        c1, d1 = _expr_to_lin_z(expr[1])
        c2, d2 = _expr_to_lin_z(expr[2])
        s = 1 if op == 'add' else -1
        d = dict(d1)
        for k, v in d2.items():
            nv = d.get(k, 0) + s * v
            if nv == 0:
                d.pop(k, None)
            else:
                d[k] = nv
        return c1 + s * c2, d
    if op == 'mul':
        c1, d1 = _expr_to_lin_z(expr[1])
        c2, d2 = _expr_to_lin_z(expr[2])
        if not d1:
            return c1 * c2, {k: v * c1 for k, v in d2.items() if v * c1 != 0}
        if not d2:
            return c1 * c2, {k: v * c2 for k, v in d1.items() if v * c2 != 0}
        raise DslParseError('DSL_NONLINEAR_IN_PRESBURGER')
    raise DslParseError('DSL_UNSUPPORTED_PRESBURGER_EXPR:' + str(op))


def _formula_to_presburger_json(f):
    op = f[0]
    if op in ('true', 'false'):
        return {'op': op}
    if op == 'not':
        return {'op': 'not', 'arg': _formula_to_presburger_json(f[1])}
    if op in ('and', 'or'):
        return {'op': op, 'args': [_formula_to_presburger_json(a) for a in f[1]]}
    if op == 'implies':
        return {'op': 'implies', 'args': [_formula_to_presburger_json(f[1]), _formula_to_presburger_json(f[2])]}
    if op in ('forall', 'exists'):
        return {'op': op, 'var': f[1], 'body': _formula_to_presburger_json(f[3])}
    if op == 'atom':
        rel, lhs, rhs = f[1], f[2], f[3]
        if rel == '|':
            m = _eval_rat(lhs)
            if m.denominator != 1 or m.numerator <= 0:
                raise DslParseError('DSL_DIVIDES_MODULUS_POS_INT')
            c, d = _expr_to_lin_z(rhs)
            return {'op': 'divides', 'm': m.numerator, 'expr': {'const': c, 'coeffs': d}}
        c, d = _expr_to_lin_z(('sub', lhs, rhs))
        if rel == '<=':
            return {'op': 'le', 'expr': {'const': c, 'coeffs': d}}
        if rel == '<':
            return {'op': 'le', 'expr': {'const': c + 1, 'coeffs': d}}
        if rel == '>=':
            return {'op': 'le', 'expr': {'const': -c, 'coeffs': {k: -v for k, v in d.items()}}}
        if rel == '>':
            return {'op': 'le', 'expr': {'const': -c + 1, 'coeffs': {k: -v for k, v in d.items()}}}
        if rel == '=':
            return {'op': 'eq', 'expr': {'const': c, 'coeffs': d}}
        if rel == '!=':
            return {'op': 'not', 'arg': {'op': 'eq', 'expr': {'const': c, 'coeffs': d}}}
    raise DslParseError('DSL_PRESBURGER_BAD_NODE:' + str(f))


def _formula_to_cad_json(f, var_index: dict):
    op = f[0]
    if op in ('true', 'false'):
        return {'op': op}
    if op == 'not':
        return {'op': 'not', 'arg': _formula_to_cad_json(f[1], var_index)}
    if op in ('and', 'or'):
        return {'op': op, 'args': [_formula_to_cad_json(a, var_index) for a in f[1]]}
    if op == 'implies':
        return {'op': 'implies', 'args': [
            _formula_to_cad_json(f[1], var_index),
            _formula_to_cad_json(f[2], var_index),
        ]}
    if op == 'atom':
        rel, lhs, rhs = f[1], f[2], f[3]
        rel_map = {'<': 'lt', '<=': 'le', '=': 'eq', '!=': 'ne', '>=': 'ge', '>': 'gt'}
        if rel not in rel_map:
            raise DslParseError('DSL_CAD_BAD_REL:' + rel)
        p = _expr_to_mpoly(('sub', lhs, rhs), var_index)
        return {'op': rel_map[rel], 'poly': _mpoly_to_json(p)}
    raise DslParseError('DSL_CAD_NON_PRENEX_QUANTIFIER')


def _expr_to_tm_json(expr):
    op = expr[0]
    if op == 'int':
        return {'op': 'const', 'value': [expr[1], 1]}
    if op == 'var':
        if expr[1] != 't':
            raise DslParseError('DSL_INTEGRAL_VAR_MUST_BE_t')
        return {'op': 'var', 'name': 't'}
    if op == 'neg':
        return {'op': 'neg', 'arg': _expr_to_tm_json(expr[1])}
    if op in ('add', 'sub', 'mul', 'div'):
        return {'op': op, 'args': [_expr_to_tm_json(expr[1]), _expr_to_tm_json(expr[2])]}
    if op == 'pow':
        k = _eval_rat(expr[2])
        if k.denominator != 1 or k.numerator < 0:
            raise DslParseError('DSL_TM_POW_NONNEG_INT')
        return {'op': 'pow', 'arg': _expr_to_tm_json(expr[1]), 'exp': k.numerator}
    if op == 'call' and expr[1] == 'exp':
        return {'op': 'exp', 'arg': _expr_to_tm_json(expr[2])}
    raise DslParseError('DSL_TM_UNSUPPORTED_EXPR:' + str(expr))


# ---------------------------------------------------------------------------
# Top-Level DSL Compiler -> Typed v2.0 Task
# ---------------------------------------------------------------------------

def compile_dsl(query: str) -> dict:
    """Compile a human/LLM mathematical string into an untrusted typed v2.0 task."""
    if type(query) is not str or not query.strip():
        raise DslParseError('DSL_EMPTY_QUERY')
    q = query.strip()

    # 1. exp(x) [prec P]
    m_exp = re.match(r'^exp\(([^)]+)\)(?:\s+prec\s+(\d+))?$', q)
    if m_exp:
        p = _Parser(_tokenize(m_exp.group(1)))
        x = _eval_rat(p.parse_expr())
        p.eat('EOF')
        prec = int(m_exp.group(2)) if m_exp.group(2) else 192
        return {'schema': fkb.BALL_TASK, 'op': 'exp_enclosure', 'x': [x.numerator, x.denominator], 'precision_bits': prec}

    # 2. banana_period(n, t) [prec P]
    m_ban = re.match(r'^banana_period\(\s*(\d+)\s*,\s*([^)]+)\)(?:\s+prec\s+(\d+))?$', q)
    if m_ban:
        n = int(m_ban.group(1))
        p = _Parser(_tokenize(m_ban.group(2)))
        t = _eval_rat(p.parse_expr())
        p.eat('EOF')
        prec = int(m_ban.group(3)) if m_ban.group(3) else 192
        return {
            'schema': fkb.BALL_TASK,
            'op': 'banana_period_enclosure',
            'edge_count': n,
            't': [t.numerator, t.denominator],
            'precision_bits': prec,
        }

    # 3. ideal_member <target> in <<g1>, <g2>, ...>
    m_im = re.match(r'^ideal_member\s+(.+?)\s+in\s+<(.+)>$', q)
    if m_im:
        p_t = _Parser(_tokenize(m_im.group(1)))
        e_t = p_t.parse_expr()
        p_t.eat('EOF')
        gen_strs = [s.strip() for s in m_im.group(2).split(',') if s.strip()]
        if not gen_strs:
            raise DslParseError('DSL_IDEAL_NO_GENERATORS')
        gen_exprs = []
        vset = set()
        _expr_vars(e_t, vset)
        for gs in gen_strs:
            pg = _Parser(_tokenize(gs))
            eg = pg.parse_expr()
            pg.eat('EOF')
            _expr_vars(eg, vset)
            gen_exprs.append(eg)
        vlist = sorted(vset) or ['x']
        vidx = {v: i for i, v in enumerate(vlist)}
        return {
            'schema': fkb.POLY_TASK,
            'op': 'ideal_membership',
            'variables': vlist,
            'target': _mpoly_to_json(_expr_to_mpoly(e_t, vidx)),
            'generators': [_mpoly_to_json(_expr_to_mpoly(g, vidx)) for g in gen_exprs],
        }

    # 4. sos: <poly> >= <const>
    if q.startswith('sos:'):
        body = q[4:].strip()
        p = _Parser(_tokenize(body))
        atom = p.parse_atom()
        p.eat('EOF')
        if atom[0] != 'atom' or atom[1] != '>=':
            raise DslParseError('DSL_SOS_EXPECTED_GE')
        slack = _eval_rat(atom[3])
        if slack < 0:
            raise DslParseError('DSL_SOS_NEGATIVE_RHS')
        vset = set()
        _expr_vars(atom[2], vset)
        vlist = sorted(vset) or ['x']
        vidx = {v: i for i, v in enumerate(vlist)}
        return {
            'schema': pae.SOS_TASK,
            'mode': 'global_nonnegative',
            'variables': vlist,
            'target': _mpoly_to_json(_expr_to_mpoly(atom[2], vidx)),
            'strict_slack': [slack.numerator, slack.denominator],
        }

    # 5. refute_sos: <g1> >= 0 & <g2> >= 0 ...
    if q.startswith('refute_sos:'):
        body = q[11:].strip()
        parts = [s.strip() for s in body.split('&') if s.strip()]
        if not parts:
            raise DslParseError('DSL_REFUTE_SOS_EMPTY')
        ineq_exprs, eq_exprs = [], []
        vset = set()
        for part in parts:
            p = _Parser(_tokenize(part))
            at = p.parse_atom()
            p.eat('EOF')
            if at[0] != 'atom':
                raise DslParseError('DSL_REFUTE_SOS_ATOM')
            rel, lhs, rhs = at[1], at[2], at[3]
            if rel == '>=':
                e = ('sub', lhs, rhs)
                _expr_vars(e, vset)
                ineq_exprs.append(e)
            elif rel == '<=':
                e = ('sub', rhs, lhs)
                _expr_vars(e, vset)
                ineq_exprs.append(e)
            elif rel == '=':
                e = ('sub', lhs, rhs)
                _expr_vars(e, vset)
                eq_exprs.append(e)
            else:
                raise DslParseError('DSL_REFUTE_SOS_REL:' + rel)
        vlist = sorted(vset) or ['x']
        vidx = {v: i for i, v in enumerate(vlist)}
        return {
            'schema': pae.SOS_TASK,
            'mode': 'semialgebraic_refutation',
            'variables': vlist,
            'inequalities': [_mpoly_to_json(_expr_to_mpoly(e, vidx)) for e in ineq_exprs],
            'equalities': [_mpoly_to_json(_expr_to_mpoly(e, vidx)) for e in eq_exprs],
            'max_half_degree': 2,
        }

    # 6. integrate <expr> on [a, b] [prec P] [deg D] [pieces M]
    m_int = re.match(
        r'^integrate\s+(.+?)\s+on\s+\[([^,\]]+),\s*([^\]]+)\](.*)$', q
    )
    if m_int:
        pe = _Parser(_tokenize(m_int.group(1)))
        expr = pe.parse_expr()
        pe.eat('EOF')
        pa = _Parser(_tokenize(m_int.group(2)))
        a = _eval_rat(pa.parse_expr())
        pa.eat('EOF')
        pb = _Parser(_tokenize(m_int.group(3)))
        b = _eval_rat(pb.parse_expr())
        pb.eat('EOF')
        opts = m_int.group(4)
        prec = int(re.search(r'\bprec\s+(\d+)', opts).group(1)) if re.search(r'\bprec\s+(\d+)', opts) else 128
        deg = int(re.search(r'\bdeg\s+(\d+)', opts).group(1)) if re.search(r'\bdeg\s+(\d+)', opts) else 18
        pieces = int(re.search(r'\bpieces\s+(\d+)', opts).group(1)) if re.search(r'\bpieces\s+(\d+)', opts) else 8
        return {
            'schema': tmb.TASK,
            'op': 'definite_integral',
            'expr': _expr_to_tm_json(expr),
            'a': [a.numerator, a.denominator],
            'b': [b.numerator, b.denominator],
            'precision_bits': prec,
            'degree': deg,
            'num_pieces': pieces,
        }

    # 7. ode y1' = rhs1, ..., y1(t0) = v1, ... on [t0, t1] [prec P] [deg D] [steps M]
    m_ode = re.match(r'^ode\s+(.+?)\s+on\s+\[([^,\]]+),\s*([^\]]+)\](.*)$', q)
    if m_ode:
        clauses = [c.strip() for c in m_ode.group(1).split(',') if c.strip()]
        pa = _Parser(_tokenize(m_ode.group(2)))
        t0 = _eval_rat(pa.parse_expr())
        pa.eat('EOF')
        pb = _Parser(_tokenize(m_ode.group(3)))
        t_end = _eval_rat(pb.parse_expr())
        pb.eat('EOF')
        opts = m_ode.group(4)
        prec = int(re.search(r'\bprec\s+(\d+)', opts).group(1)) if re.search(r'\bprec\s+(\d+)', opts) else 128
        deg = int(re.search(r'\bdeg\s+(\d+)', opts).group(1)) if re.search(r'\bdeg\s+(\d+)', opts) else 14
        steps = int(re.search(r'\bsteps\s+(\d+)', opts).group(1)) if re.search(r'\bsteps\s+(\d+)', opts) else 12

        rhs_map = {}
        init_map = {}
        y_order = []
        for cl in clauses:
            md = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)'\s*=\s*(.+)$", cl)
            mi = re.match(r'^([A-Za-z_][A-Za-z0-9_]*)\(([^)]+)\)\s*=\s*(.+)$', cl)
            if md:
                yn = md.group(1)
                if yn not in y_order:
                    y_order.append(yn)
                pr = _Parser(_tokenize(md.group(2)))
                rhs_map[yn] = pr.parse_expr()
                pr.eat('EOF')
            elif mi:
                yn = mi.group(1)
                pt0 = _Parser(_tokenize(mi.group(2)))
                if _eval_rat(pt0.parse_expr()) != t0:
                    raise DslParseError('DSL_ODE_INIT_TIME_MISMATCH')
                pv = _Parser(_tokenize(mi.group(3)))
                init_map[yn] = _eval_rat(pv.parse_expr())
                pv.eat('EOF')
            else:
                raise DslParseError('DSL_ODE_BAD_CLAUSE:' + cl)
        if not y_order or set(y_order) != set(init_map):
            raise DslParseError('DSL_ODE_MISSING_RHS_OR_INIT')
        var_index = {'t': 0}
        for i, yn in enumerate(y_order):
            var_index[yn] = i + 1
        return {
            'schema': tmb.TASK,
            'op': 'ode_ivp',
            'dim': len(y_order),
            'rhs': [_mpoly_to_json(_expr_to_mpoly(rhs_map[yn], var_index)) for yn in y_order],
            't0': [t0.numerator, t0.denominator],
            't_end': [t_end.numerator, t_end.denominator],
            'y0': [[init_map[yn].numerator, init_map[yn].denominator] for yn in y_order],
            'precision_bits': prec,
            'degree': deg,
            'num_steps': steps,
        }

    # 8. Quantified formulas over R (CAD) or Z (Presburger O(witness))
    if q.startswith('forall ') or q.startswith('exists '):
        p = _Parser(_tokenize(q))
        f = p.parse_formula()
        p.eat('EOF')
        # Inspect domain annotations across all quantifiers
        doms = set()
        def _collect_doms(node):
            if node[0] in ('forall', 'exists'):
                if node[2] is not None:
                    doms.add(node[2])
                _collect_doms(node[3])
            elif node[0] == 'not':
                _collect_doms(node[1])
            elif node[0] in ('and', 'or'):
                for a in node[1]:
                    _collect_doms(a)
            elif node[0] == 'implies':
                _collect_doms(node[1])
                _collect_doms(node[2])
        _collect_doms(f)
        if doms == {'Z'}:
            return {'schema': pwb.TASK, 'formula': _formula_to_presburger_json(f)}
        if doms == {'R'}:
            # Extract prenex quantifier block for CAD
            quants = []
            variables = []
            cur = f
            while cur[0] in ('forall', 'exists'):
                quants.append({'op': cur[0], 'var': cur[1]})
                variables.append(cur[1])
                cur = cur[3]
            vidx = {v: i for i, v in enumerate(variables)}
            return {
                'schema': pae.CAD_TASK,
                'variables': variables,
                'quantifiers': quants,
                'matrix': _formula_to_cad_json(cur, vidx),
            }
        raise DslParseError('DSL_EXPLICIT_UNIFORM_DOMAIN_R_OR_Z_REQUIRED')

    # 9. v2.1 Sturm real-root isolation: "sturm: x^3 - 2 = 0 [tol 1/1000]"
    if q.startswith('sturm:'):
        body = q[6:].strip()
        tol_frac = Fraction(1, 1000)
        m_tol = re.search(r'\btol\s+([0-9]+(?:/[0-9]+)?)\s*$', body)
        if m_tol:
            tol_frac = Fraction(m_tol.group(1))
            body = body[:m_tol.start()].strip()
        if '=' in body:
            lhs_s, rhs_s = body.split('=', 1)
            poly_str = f'({lhs_s.strip()}) - ({rhs_s.strip()})'
        else:
            poly_str = body
        p = _Parser(_tokenize(poly_str))
        expr = p.parse_expr()
        p.eat('EOF')
        vset = set()
        _expr_vars(expr, vset)
        if len(vset) > 1:
            raise DslParseError('DSL_STURM_REQUIRES_UNIVARIATE_POLY')
        var_name = next(iter(vset)) if vset else 'x'
        mp = _expr_to_mpoly(expr, {var_name: 0})
        max_deg = max((e[0] for e in mp), default=0)
        coeffs = [[0, 1] for _ in range(max_deg + 1)]
        for exp, val in mp.items():
            coeffs[exp[0]] = [val.numerator, val.denominator]
        return {
            'schema': sturm_s.TASK,
            'poly': coeffs,
            'max_width': [tol_frac.numerator, tol_frac.denominator],
        }

    # 10. v2.1 Exact Rational LLL: "lll: [[1,1,1],[-1,0,2],[3,5,6]]"
    if q.startswith('lll:'):
        raw = q[4:].strip()
        try:
            basis = json.loads(raw)
        except json.JSONDecodeError as exc:
            raise DslParseError(f'DSL_LLL_JSON_BASIS_ERROR:{exc}')
        return {
            'schema': lll_s.TASK,
            'op': 'lll_reduce',
            'basis': basis,
            'delta': [3, 4],
        }

    # 11. v2.1 Linear Recurrence & GF: "recurrence: coeffs [1,1] init [0,1] n 100"
    if q.startswith('recurrence:'):
        body = q[11:].strip()
        m_rec = re.match(r'^coeffs\s+(\[[^\]]+\])\s+init\s+(\[[^\]]+\])\s+n\s+(\d+)$', body)
        if not m_rec:
            raise DslParseError('DSL_RECURRENCE_SYNTAX: expected "recurrence: coeffs [...] init [...] n <int>"')
        try:
            coeffs = json.loads(m_rec.group(1))
            initial = json.loads(m_rec.group(2))
        except json.JSONDecodeError as exc:
            raise DslParseError(f'DSL_RECURRENCE_JSON:{exc}')
        return {
            'schema': rec_s.TASK,
            'coeffs': coeffs,
            'initial': initial,
            'target_n': int(m_rec.group(3)),
        }

    # 12. v2.1 Spectral & Combinatorial Graph: "graph_trees: [[...]]", "graph_charpoly: [[...]]", "graph_bipartite: [[...]]"
    for prefix, op_name in (
        ('graph_trees:', 'charpoly_and_trees'),
        ('graph_charpoly:', 'charpoly_and_trees'),
        ('graph_bipartite:', 'bipartite_certificate'),
    ):
        if q.startswith(prefix):
            raw = q[len(prefix):].strip()
            try:
                adj = json.loads(raw)
            except json.JSONDecodeError as exc:
                raise DslParseError(f'DSL_GRAPH_JSON_MATRIX:{exc}')
            if not isinstance(adj, list) or not adj or not all(isinstance(r, list) and len(r) == len(adj) for r in adj):
                raise DslParseError('DSL_GRAPH_EXPECTED_SQUARE_ADJACENCY_MATRIX')
            n = len(adj)
            edges = []
            for i in range(n):
                for j in range(i + 1, n):
                    w = int(adj[i][j])
                    for _ in range(w):
                        edges.append([i, j])
            return {
                'schema': sg_s.TASK,
                'op': op_name,
                'n_vertices': n,
                'edges': edges,
            }

    raise DslParseError('DSL_UNRECOGNIZED_QUERY_FORM')


def solve_dsl(engine, task):
    """Compile DSL string, solve via MathEngine, and optionally discharge to Lean 4 Core."""
    try:
        require_ram()
        if type(task) is not dict or not (set(task) <= {'schema', 'query', 'lean_certify'}) or task.get('schema') != TASK:
            raise DslParseError('DSL_TASK_FIELDS_OR_SCHEMA')
        query = task.get('query')
        lean_certify = task.get('lean_certify', False)
        if type(lean_certify) is not bool:
            raise DslParseError('DSL_LEAN_CERTIFY_BOOL')

        compiled_task = compile_dsl(query)
        res = engine.solve(compiled_task, learn=False)
        out = {
            'schema': RESULT,
            'query': query,
            'routed_schema': compiled_task['schema'],
            'compiled_task': compiled_task,
            'disposition': res.get('disposition'),
            'mathematical_disposition': res.get('mathematical_disposition'),
            'result': res,
            'proof_authority': res.get('proof_authority', {'replay_accepted': False}),
        }
        if lean_certify and res.get('certificate') is not None:
            lean_out = engine.solve({
                'schema': l4.REQUEST,
                'native_certificate': res['certificate'],
                'mode': 'execute_kernel',
                'timeout_seconds': 30,
            }, learn=False)
            out['lean4'] = lean_out
            out['proof_authority'] = {
                **out['proof_authority'],
                'lean_kernel_accepted': lean_out.get('proof_authority', {}).get('lean_kernel_accepted', False),
                'zero_sorry': lean_out.get('proof_authority', {}).get('zero_sorry', False),
            }
        return out
    except (DslParseError, ValueError, KeyError, TypeError) as err:
        return {
            'schema': RESULT,
            'disposition': 'FAIL_CLOSED',
            'mathematical_disposition': 'SOURCE_UNTRUSTED',
            'reason': str(err)[:180],
            'proof_authority': {'replay_accepted': False},
        }
