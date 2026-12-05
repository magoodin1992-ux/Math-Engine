#!/usr/bin/env python3
"""Math Engine v2.1 — Zero-Dependency Pure-Python MCP Server (stdio JSON-RPC 2.0).

Plugs directly into Claude Code, OpenAI Codex, Cursor, Antigravity, Gemini CLI,
OpenCode, and any Model Context Protocol (MCP) client with ZERO pip installs!

Supports both standard MCP stdio transport styles automatically:
  - Newline-delimited JSON-RPC 2.0 messages (MCP 2024-11-05+ stdio standard)
  - LSP-style `Content-Length: N\\r\\n\\r\\n` framed JSON-RPC 2.0 messages

Exposes 10 research-grade mathematical tools and 3 live documentation resources:
  Tools:
    1. math_ask                 - Natural mathematical DSL query across all pillars
    2. math_solve               - Execute any of the 64+ typed capability schemas
    3. math_verify              - Independent v0 checker replay of any certificate/DAG
    4. math_capabilities        - Search & inspect registered Core + Extension capabilities
    5. math_describe_capability - Get exact JSON input schema & working example template
    6. math_compose_dag         - Compose & certify a cross-theory Pillar C Proof DAG
    7. math_countermodel_hunt   - Move-37 exact countermodel search over Z, Q, Z/mZ, M_2(Z)
    8. math_scaffold_extension  - Scaffold a new AST-isolated extension under extensions/
    9. math_audit_extension     - Static AST + live tamper audit of an extension
   10. math_doctor              - Environment diagnostics (Rust kernel, Lean 4, RAM, extensions)

  Resources:
    - math://docs/research-guide
    - math://docs/extension-guide
    - math://manifest/capabilities

Run:
  python mcp_server.py
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import platform
import sys
import traceback

REPO_ROOT = Path(__file__).resolve().parent
ENGINE_DIR = REPO_ROOT / 'engine'
SCRIPTS_DIR = REPO_ROOT / 'scripts'
for _p in (str(ENGINE_DIR), str(SCRIPTS_DIR)):
    if _p not in sys.path:
        sys.path.insert(0, _p)

from math_cipher.native_brain import MathEngine
from math_cipher import extension_loader
from math_cipher import fast_kernel_bridge
from math_cipher import lean4_v2_bridge
from math_cipher import math_dsl_router
from math_cipher import unified_proof_dag
from math_cipher import countermodel_hunt_solver
import math_memory_guard

SERVER_NAME = 'math-engine-v2.1'
SERVER_VERSION = '2.1.0'
PROTOCOL_VERSION = '2024-11-05'

# Curated templates for the most heavily used research schemas
CAPABILITY_EXAMPLES: dict[str, dict] = {
    'MATH_ENGINE_DSL_SOLVE_TASK_V1': {
        'summary': 'Unified natural mathematical DSL across CAD, Presburger, SOS, Taylor models, Balls, Ideal membership, Sturm, LLL, Recurrences, and Spectral Graphs.',
        'example': {
            'schema': 'MATH_ENGINE_DSL_SOLVE_TASK_V1',
            'query': 'sos: 2*x^4 + 2*x^3*y - x^2*y^2 + 5*y^4 >= 0',
            'lean_certify': False,
        },
    },
    'MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1': {
        'summary': 'Exact univariate Sturm real-root isolation over Q[x] with square-free factorization and arbitrary-precision rational isolating intervals.',
        'example': {
            'schema': 'MATH_ENGINE_STURM_ROOT_ISOLATION_TASK_V1',
            'poly': [[-2, 1], [0, 1], [0, 1], [1, 1]],
            'max_width': [1, 1000000],
        },
    },
    'MATH_ENGINE_LATTICE_LLL_TASK_V1': {
        'summary': 'Exact rational LLL lattice basis reduction (op="lll_reduce") or exact integer relation finder (op="integer_relation", values=[...]).',
        'example': {
            'schema': 'MATH_ENGINE_LATTICE_LLL_TASK_V1',
            'op': 'lll_reduce',
            'basis': [[1, 1, 1], [-1, 0, 2], [3, 5, 6]],
            'delta': [3, 4],
        },
    },
    'MATH_ENGINE_RECURRENCE_GF_TASK_V1': {
        'summary': 'Exact linear recurrence nth term via O(k^3 log n) companion-matrix binary squaring + rational generating function P(x)/Q(x) proof.',
        'example': {
            'schema': 'MATH_ENGINE_RECURRENCE_GF_TASK_V1',
            'coeffs': [1, 1],
            'initial': [0, 1],
            'target_n': 100,
        },
    },
    'MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1': {
        'summary': 'Exact Faddeev-LeVerrier characteristic polynomial + Kirchhoff spanning trees (op="charpoly_and_trees"), bipartite/odd-cycle witness (op="bipartite_certificate"), and exact rational max-flow=min-cut (op="max_flow_min_cut").',
        'example': {
            'schema': 'MATH_ENGINE_SPECTRAL_GRAPH_TASK_V1',
            'op': 'charpoly_and_trees',
            'n_vertices': 4,
            'edges': [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]],
        },
    },
    'MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1': {
        'summary': 'Move-37 exact countermodel hunter over Z, Q, Z_mod_m, or matrix_2x2_Z. Returns REFUTED with certified countermodel or honest UNRESOLVED (OPEN_NO_COUNTERMODEL_IN_BOX).',
        'example': {
            'schema': 'MATH_ENGINE_COUNTERMODEL_HUNT_TASK_V1',
            'domain': 'matrix_2x2_Z',
            'variables': ['A', 'B'],
            'premises': [],
            'conclusion': {
                'op': 'eq',
                'left': {'op': 'mul', 'left': {'op': 'var', 'name': 'A'}, 'right': {'op': 'var', 'name': 'B'}},
                'right': {'op': 'mul', 'left': {'op': 'var', 'name': 'B'}, 'right': {'op': 'var', 'name': 'A'}},
            },
            'search_bound': 1,
            'max_candidates': 2000,
        },
    },
    'MATH_ENGINE_V2_PROOF_DAG_TASK_V1': {
        'summary': 'Pillar C Cross-Theory Proof DAG composing certified leaves from Presburger, Rational Linear, Polynomial Syzygy, Dyadic Balls, and Taylor Models.',
        'example': {
            'schema': 'MATH_ENGINE_V2_PROOF_DAG_TASK_V1',
            'nodes': [
                {'rule': 'EMBED_Z_TO_Q_ORDER', 'lhs': 3, 'rhs': 4, 'op': '<'},
                {'rule': 'EMBED_Q_TO_R_ORDER', 'lhs': [3, 1], 'rhs': [4, 1], 'op': '<'},
                {'rule': 'CONJUNCTION', 'parents': [0, 1]},
            ],
            'root': 2,
        },
    },
}


TOOLS_SPEC = [
    {
        'name': 'math_ask',
        'description': (
            'Solve a mathematical query using Math Engine v2.1 natural DSL with independent zero-import v0 proof replay. '
            'Supports real QE ("forall x, y in R: x^2 + y^2 >= 2*x*y"), integer Presburger ("forall x in Z: ..."), '
            'SOS ("sos: 2*x^4 + ... >= 0"), Positivstellensatz ("refute_sos: ..."), validated Taylor integrals '
            '("integrate 1/(1+t^2) on [0, 1]"), validated ODE IVPs ("ode y\' = t + y^2, y(0) = 0 on [0, 1]"), '
            'arbitrary-precision balls ("exp(10) prec 256", "banana_period(5, 1/30) prec 256"), '
            'ideal membership ("ideal_member y^3 - z^2 in <x^2 - y, x^3 - z>"), Sturm real roots ("sturm: x^3 - 2 = 0"), '
            'exact LLL ("lll: [[1,1,1],[-1,0,2],[3,5,6]]"), linear recurrences ("recurrence: coeffs [1,1] init [0,1] n 100"), '
            'and exact graphs ("graph_trees: ...", "graph_charpoly: ...", "graph_bipartite: ...").'
        ),
        'inputSchema': {
            'type': 'object',
            'properties': {
                'query': {'type': 'string', 'description': 'Mathematical DSL query string.'},
                'lean_certify': {
                    'type': 'boolean',
                    'default': False,
                    'description': 'Also emit and (if Lean 4 is installed) kernel-check a Lean 4 Core theorem.',
                },
            },
            'required': ['query'],
        },
    },
    {
        'name': 'math_solve',
        'description': (
            'Execute any of the 64+ registered Core or Extension typed task schemas directly through MathEngine.solve(). '
            'Call math_capabilities or math_describe_capability first to inspect available schemas.'
        ),
        'inputSchema': {
            'type': 'object',
            'properties': {
                'task': {'type': 'object', 'description': 'Typed task object containing a registered "schema" field.'},
                'learn': {'type': 'boolean', 'default': False, 'description': 'Whether to record verified results in local learning store.'},
            },
            'required': ['task'],
        },
    },
    {
        'name': 'math_verify',
        'description': (
            'Independently replay and audit any sealed certificate or Proof DAG through its zero-import v0 checker. '
            'Never trusts caller claims; fails closed on any single-bit tamper even with a recomputed SHA-256.'
        ),
        'inputSchema': {
            'type': 'object',
            'properties': {
                'certificate': {'type': 'object', 'description': 'Sealed certificate dict containing "schema" and "sha256".'},
            },
            'required': ['certificate'],
        },
    },
    {
        'name': 'math_capabilities',
        'description': 'List all registered Core and Extension capabilities, optionally filtered by family or keyword.',
        'inputSchema': {
            'type': 'object',
            'properties': {
                'family': {'type': 'string', 'description': 'Optional substring filter on capability family.'},
                'search': {'type': 'string', 'description': 'Optional keyword search across schema and description.'},
            },
        },
    },
    {
        'name': 'math_describe_capability',
        'description': 'Inspect full metadata, source/checker SHA-256 pins, and working JSON input template for a capability schema.',
        'inputSchema': {
            'type': 'object',
            'properties': {
                'schema': {'type': 'string', 'description': 'Exact request_schema or unique substring.'},
            },
            'required': ['schema'],
        },
    },
    {
        'name': 'math_compose_dag',
        'description': 'Build and independently verify a Pillar C Cross-Theory Proof DAG combining multiple certified leaves without silent coercions.',
        'inputSchema': {
            'type': 'object',
            'properties': {
                'nodes': {'type': 'array', 'items': {'type': 'object'}, 'description': 'Ordered list of DAG node dicts.'},
                'root': {'type': 'integer', 'description': '0-based index of the root conclusion node.'},
            },
            'required': ['nodes', 'root'],
        },
    },
    {
        'name': 'math_countermodel_hunt',
        'description': (
            'Move-37 exact countermodel hunter over Z, Q, Z_mod_m, or matrix_2x2_Z. '
            'Use BEFORE trying to prove a conjecture to search for an exact certified refutation. '
            'Returns REFUTED with a v0-checked witness if found, or honest OPEN (never PROVED) if the search box is exhausted.'
        ),
        'inputSchema': {
            'type': 'object',
            'properties': {
                'domain': {'type': 'string', 'enum': ['Z', 'Q', 'Z_mod_m', 'matrix_2x2_Z']},
                'variables': {'type': 'array', 'items': {'type': 'string'}},
                'premises': {'type': 'array', 'items': {'type': 'object'}, 'default': []},
                'conclusion': {'type': 'object', 'description': 'AST predicate (eq, ne, lt, le, gt, ge with left/right; and, or, not, divides).'},
                'modulus': {'type': 'integer', 'description': 'Required iff domain == "Z_mod_m".'},
                'search_bound': {'type': 'integer', 'default': 3},
                'max_candidates': {'type': 'integer', 'default': 5000},
            },
            'required': ['domain', 'variables', 'conclusion'],
        },
    },
    {
        'name': 'math_scaffold_extension',
        'description': 'Scaffold a brand-new AST-isolated Math Engine extension under extensions/<name>/ with manifest, zero-import checker, solver, and hostile tamper test.',
        'inputSchema': {
            'type': 'object',
            'properties': {
                'name': {'type': 'string', 'description': 'Lowercase snake_case extension name.'},
                'family': {'type': 'string', 'default': 'EXTENSION_CUSTOM'},
                'description': {'type': 'string', 'default': 'Custom exact mathematical operation'},
                'author': {'type': 'string', 'default': 'LLM Researcher'},
                'overwrite': {'type': 'boolean', 'default': False},
            },
            'required': ['name'],
        },
    },
    {
        'name': 'math_audit_extension',
        'description': 'Run the fail-closed static AST zero-import isolation audit, registry load check, and test suite on an extension directory.',
        'inputSchema': {
            'type': 'object',
            'properties': {
                'path': {'type': 'string', 'description': 'Path to extension directory (absolute or relative to repo root).'},
                'run_tests': {'type': 'boolean', 'default': True},
            },
            'required': ['path'],
        },
    },
    {
        'name': 'math_doctor',
        'description': 'Return full Math Engine v2.1 health diagnostics: capability counts, loaded/rejected extensions, Rust fast kernel status, optional Lean 4 status, and RAM guard headroom.',
        'inputSchema': {
            'type': 'object',
            'properties': {},
        },
    },
]


RESOURCES_SPEC = [
    {
        'uri': 'math://docs/research-guide',
        'name': 'LLM Mathematical Research Guide',
        'description': 'Complete operating manual for LLMs using Math Engine v2.1 for exact mathematical research.',
        'mimeType': 'text/markdown',
    },
    {
        'uri': 'math://docs/extension-guide',
        'name': 'LLM Extension Development Guide',
        'description': 'Step-by-step handbook teaching LLMs how to add new AST-isolated mathematical operations.',
        'mimeType': 'text/markdown',
    },
    {
        'uri': 'math://manifest/capabilities',
        'name': 'Live Capability Manifest',
        'description': 'Full JSON manifest of all registered Core + Extension capabilities with SHA-256 pins.',
        'mimeType': 'application/json',
    },
]


def _build_doctor_report(engine: MathEngine) -> dict:
    mf = engine.capability_manifest()
    ext_schemas = {e['task_schema'] for e in extension_loader.LOADED_EXTENSIONS}
    core_count = sum(1 for c in mf if c['request_schema'] not in ext_schemas)
    mem = math_memory_guard.ram_status()
    return {
        'engine': 'MATH_ENGINE_V2.1_PUBLIC_LLM_RESEARCH_EDITION',
        'version': SERVER_VERSION,
        'python': platform.python_version(),
        'platform': platform.platform(),
        'capabilities_total': len(mf),
        'capabilities_core': core_count,
        'capabilities_extensions': len(extension_loader.LOADED_EXTENSIONS),
        'loaded_extensions': extension_loader.LOADED_EXTENSIONS,
        'rejected_extensions': extension_loader.REJECTED_EXTENSIONS,
        'rust_fast_kernel_available': fast_kernel_bridge._DEFAULT_BIN.is_file(),
        'rust_fast_kernel_path': str(fast_kernel_bridge._DEFAULT_BIN),
        'lean4_available': lean4_v2_bridge.is_lean_available(),
        'lean4_path': str(lean4_v2_bridge._find_lean_binary()) if lean4_v2_bridge.is_lean_available() else None,
        'ram_guard': mem,
        'offline_strict': True,
        'echr_target': '0.0%',
    }


def _handle_tool_call(engine: MathEngine, name: str, args: dict) -> dict:
    args = args or {}

    if name == 'math_ask':
        query = args.get('query', '')
        lean_certify = bool(args.get('lean_certify', False))
        return engine.solve({
            'schema': math_dsl_router.TASK,
            'query': query,
            'lean_certify': lean_certify,
        }, learn=False)

    if name == 'math_solve':
        task = args.get('task')
        learn = bool(args.get('learn', False))
        return engine.solve(task, learn=learn)

    if name == 'math_verify':
        cert = args.get('certificate')
        return engine.verify(cert)

    if name == 'math_capabilities':
        fam_filter = (args.get('family') or '').strip().lower()
        search = (args.get('search') or '').strip().lower()
        ext_schemas = {e['task_schema'] for e in extension_loader.LOADED_EXTENSIONS}
        rows = []
        for c in engine.capability_manifest():
            if fam_filter and fam_filter not in c['family'].lower():
                continue
            if search and search not in (c['request_schema'] + ' ' + c['family'] + ' ' + c['description']).lower():
                continue
            rows.append({
                'request_schema': c['request_schema'],
                'proof_schema': c['proof_schema'],
                'family': c['family'],
                'kind': 'extension' if c['request_schema'] in ext_schemas else 'core',
                'description': c['description'],
                'authority': c['authority'],
                'resource_contract': c['resource_contract'],
            })
        return {'count': len(rows), 'capabilities': rows}

    if name == 'math_describe_capability':
        target = (args.get('schema') or '').strip()
        mf = engine.capability_manifest()
        matches = [c for c in mf if c['request_schema'] == target]
        if not matches:
            matches = [c for c in mf if target.lower() in c['request_schema'].lower()]
        if not matches:
            return {'status': 'NOT_FOUND', 'query': target}
        cap = matches[0]
        extra = CAPABILITY_EXAMPLES.get(cap['request_schema'], {})
        # Check extension manifest examples as well
        for ext in extension_loader.LOADED_EXTENSIONS:
            if ext['task_schema'] == cap['request_schema']:
                mpath = Path(ext['path']) / 'manifest.json'
                if mpath.is_file():
                    mdata = json.loads(mpath.read_text(encoding='utf-8'))
                    extra = {'examples': mdata.get('examples', []), 'extension_manifest': mdata}
        return {'capability': cap, 'guide': extra, 'other_matches': [m['request_schema'] for m in matches[1:6]]}

    if name == 'math_compose_dag':
        return engine.solve({
            'schema': unified_proof_dag.TASK,
            'nodes': args.get('nodes', []),
            'root': args.get('root', 0),
        }, learn=False)

    if name == 'math_countermodel_hunt':
        task = {
            'schema': countermodel_hunt_solver.TASK,
            'domain': args['domain'],
            'variables': args['variables'],
            'premises': args.get('premises', args.get('assumptions', [])),
            'conclusion': args.get('conclusion', args.get('conjecture')),
            'search_bound': int(args.get('search_bound', 3)),
            'max_candidates': int(args.get('max_candidates', 5000)),
        }
        if 'modulus' in args and args['modulus'] is not None:
            task['modulus'] = int(args['modulus'])
        return engine.solve(task, learn=False)

    if name == 'math_scaffold_extension':
        import scaffold_extension as scaf
        return scaf.scaffold_extension(
            args['name'],
            family=args.get('family', 'EXTENSION_CUSTOM'),
            description=args.get('description', 'Custom exact mathematical operation'),
            author=args.get('author', 'LLM Researcher'),
            overwrite=bool(args.get('overwrite', False)),
        )

    if name == 'math_audit_extension':
        import verify_extension as vext
        raw_path = Path(args['path'])
        target = raw_path if raw_path.is_absolute() else (REPO_ROOT / raw_path)
        return vext.verify_extension(target, run_tests=bool(args.get('run_tests', True)))

    if name == 'math_doctor':
        return _build_doctor_report(engine)

    raise ValueError(f'UNKNOWN_TOOL:{name}')


def _handle_resource_read(engine: MathEngine, uri: str) -> dict:
    if uri == 'math://docs/research-guide':
        p = REPO_ROOT / 'LLM_RESEARCH_GUIDE.md'
        text = p.read_text(encoding='utf-8') if p.is_file() else '# LLM_RESEARCH_GUIDE.md not found'
        return {'contents': [{'uri': uri, 'mimeType': 'text/markdown', 'text': text}]}
    if uri == 'math://docs/extension-guide':
        p = REPO_ROOT / 'LLM_EXTENSION_DEVELOPMENT_GUIDE.md'
        text = p.read_text(encoding='utf-8') if p.is_file() else '# LLM_EXTENSION_DEVELOPMENT_GUIDE.md not found'
        return {'contents': [{'uri': uri, 'mimeType': 'text/markdown', 'text': text}]}
    if uri == 'math://manifest/capabilities':
        text = json.dumps(engine.capability_manifest(), indent=2, sort_keys=True)
        return {'contents': [{'uri': uri, 'mimeType': 'application/json', 'text': text}]}
    raise ValueError(f'UNKNOWN_RESOURCE_URI:{uri}')


class _StdioTransport:
    """Auto-detects newline-delimited JSON vs Content-Length framed JSON-RPC."""

    def __init__(self, rstream, wstream):
        self.r = rstream
        self.w = wstream
        self.use_content_length = False

    def read_message(self):
        while True:
            line = self.r.readline()
            if not line:
                return None
            stripped = line.strip()
            if not stripped:
                continue
            if stripped.lower().startswith(b'content-length:'):
                self.use_content_length = True
                length = int(stripped.split(b':', 1)[1].strip())
                # Read remaining headers until blank line
                while True:
                    hdr = self.r.readline()
                    if not hdr or hdr in (b'\r\n', b'\n'):
                        break
                payload = self.r.read(length)
                return json.loads(payload.decode('utf-8'))
            return json.loads(stripped.decode('utf-8'))

    def write_message(self, msg: dict):
        raw = json.dumps(msg, separators=(',', ':'), ensure_ascii=False).encode('utf-8')
        if self.use_content_length:
            header = f'Content-Length: {len(raw)}\r\n\r\n'.encode('ascii')
            self.w.write(header + raw)
        else:
            self.w.write(raw + b'\n')
        self.w.flush()


def dispatch_rpc(engine: MathEngine, req: dict) -> dict | None:
    """Pure JSON-RPC 2.0 dispatcher (also directly importable for unit testing)."""
    method = req.get('method')
    req_id = req.get('id')
    params = req.get('params') or {}

    # Notifications have no id -> no response required
    if method == 'notifications/initialized' or (req_id is None and str(method).startswith('notifications/')):
        return None

    try:
        if method == 'initialize':
            client_proto = params.get('protocolVersion') or PROTOCOL_VERSION
            result = {
                'protocolVersion': client_proto if isinstance(client_proto, str) else PROTOCOL_VERSION,
                'capabilities': {
                    'tools': {'listChanged': False},
                    'resources': {'subscribe': False, 'listChanged': False},
                },
                'serverInfo': {'name': SERVER_NAME, 'version': SERVER_VERSION},
                'instructions': (
                    'Math Engine v2.1 is a zero-float, zero-hallucination (ECHR=0.0%) exact mathematical '
                    'research kernel. Every proof is independently verified by a zero-import v0 checker. '
                    'Read math://docs/research-guide before deep research and math://docs/extension-guide '
                    'before adding new operations.'
                ),
            }
        elif method == 'ping':
            result = {}
        elif method == 'tools/list':
            result = {'tools': TOOLS_SPEC}
        elif method == 'tools/call':
            tool_name = params.get('name')
            tool_args = params.get('arguments') or {}
            payload = _handle_tool_call(engine, tool_name, tool_args)
            result = {
                'content': [{'type': 'text', 'text': json.dumps(payload, indent=2, sort_keys=True)}],
                'isError': False,
            }
        elif method == 'resources/list':
            result = {'resources': RESOURCES_SPEC}
        elif method == 'resources/read':
            result = _handle_resource_read(engine, params.get('uri', ''))
        else:
            return {
                'jsonrpc': '2.0',
                'id': req_id,
                'error': {'code': -32601, 'message': f'Method not found: {method}'},
            }

        return {'jsonrpc': '2.0', 'id': req_id, 'result': result}
    except Exception as exc:
        return {
            'jsonrpc': '2.0',
            'id': req_id,
            'error': {
                'code': -32000,
                'message': f'{type(exc).__name__}: {exc}',
                'data': traceback.format_exc()[-800:],
            },
        }


def serve_stdio():
    transport = _StdioTransport(sys.stdin.buffer, sys.stdout.buffer)
    with MathEngine() as engine:
        while True:
            try:
                req = transport.read_message()
            except Exception as exc:
                transport.write_message({
                    'jsonrpc': '2.0',
                    'id': None,
                    'error': {'code': -32700, 'message': f'Parse error: {exc}'},
                })
                continue
            if req is None:
                break
            resp = dispatch_rpc(engine, req)
            if resp is not None:
                transport.write_message(resp)


if __name__ == '__main__':
    serve_stdio()
