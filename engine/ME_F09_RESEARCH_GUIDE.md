# ME-F09 — foreground mathematical research notebook

Math Engine MCP API 1.9.0 retains exactly four public operations. Use `math_goal` with `proof_dag` as follows, under a manually initiated foreground invocation:

```json
{"schema":"MATH_ENGINE_F09_RESEARCH_STEP_REQUEST_V1","goal":{"relation":"linear_constraints","variables":["x"],"constraints":[{"coefficients":[1],"op":"<=","rhs":0},{"coefficients":[1],"op":">=","rhs":1}]},"budget":1}
```

To continue an actual `RESOURCE_DEFERRED` investigation, submit the **identical** `goal`, a new explicit bounded `budget`, and `"previous": <checkpoint>` from the preceding call. The stored checkpoint is input data, not an authenticated log. Prior source pins, exact goal, bounded budget and native proof-node replay are checked. To inspect it without running mathematics:

```json
{"schema":"MATH_ENGINE_F09_RESEARCH_INSPECT_REQUEST_V1","goal":{"relation":"..."},"checkpoint":{"...":"previous checkpoint"}}
```

Save meaningful checkpoint and final native certificate data under **Research**, not Runtime. **Do not** treat checksum integrity as mathematical proof; inspect returns `UNRESOLVED` and `replay_accepted:false`. For a proved result, obtain its actual native certificate and use the existing `math_check` independent verifier. Native theorem FOL conclusions are *premise-relative entailments*, not world truth. `REFUTED` in a scoped search is not necessarily global conjecture refutation. Work budget is an allocation limit; actual work and elapsed time are not instrumented. There are no automated search retries, scheduled checks, or remote services.

Lean ME-DUD-14 external verification remains deferred and is not a native-development blocker. N/R/H journal revision 19 is not modified by F09.
