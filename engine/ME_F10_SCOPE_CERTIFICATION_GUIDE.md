# ME-F10 manual native generalization examination

Local MCP API 1.10.0 retains the existing four tool names.

Use `math_goal` on one already-produced, independently checkable native
certificate at a time, with:

    {"proof_dag": {"schema": "MATH_ENGINE_F10_SINGLE_CASE_REQUEST_V1",
      "case_id": "unique-human-case-id", "claimed_request": { ... exact original request ... },
      "requested_scope": "EXACT_CERTIFICATE_SCOPE", "certificate": { ... }}}

The response binds the *exact native request* to the original source-pinned
replayer, preserves the refutation/proof distinction and reports an explicit
mathematical scope. Separately submit its `certificate` under `math_check`
to re-evaluate the entire single-case receipt. The optional scope value
`UNRESTRICTED_GLOBAL_THEOREM` is deliberately never certified by this
finite examination interface; it produces an open obligation.

This is not an unattended runner, benchmark suite, autonomous scheduler,
proof generator, theorem-formalization engine or independent external kernel.
The original mathematical proof checkers remain unmodified. It handles ME-F04,
ME-F05, ME-F06 method/correction receipts and ME-F08 checked certificates.
Other native families continue to use their original independent checkers.
All per-case observations and the engineering examination report belong in
Research, not Runtime. A signed or hashed wrapper without a valid native
replay is not proof. This release does not certify arbitrary mathematical
problems, unrestricted natural language understanding, or Erdős–Straus.
Lean kernel certification remains Operator-deferred under ME-DUD-14.
