# MATH ENGINE — ACTIVE FILE PLACEMENT CONTRACT

**Authority:** This routing contract supersedes earlier instructions to save every DUD record inside the runtime. It does not supersede the requirement to preserve verified mathematical evidence. Applies to all future Math Engine workers.

## Three strictly distinct artifact domains

**RUNTIME — `MATH_ENGINE_RUNTIME_CORE.zip` (root `engine/`)**
- Put only executable source (`engine/math_cipher/*.py`, native interface modules), active necessary knowledge (`engine/knowledge/*`), trusted compact parent proof resources (`engine/native_brain/` compact files), pinned source documents needed by running code, and short operating instructions here.
- Only admit a source modification when it fixes a demonstrated capability or inference limitation; preserve existing source and proof semantics. Write native N/R/H learning only via the engine's checked learning interface, preserving the ledger chain and revision.
- No individual prime case artifacts, no DUD reports, no replay transcripts, no generated exam sets, no historical checkpoints, no parent full ZIPs, no temporary extracted databases, no logs, no `__pycache__`, no `.pyc`, no `-wal`/`-shm` snapshot files.
- An increase in the runtime requires an explicit manifest entry for changed source, actively queried knowledge, or mandatory trust resources; never increase runtime to store unconsumed evidence.

**RESEARCH — `MATH_ENGINE_RESEARCH_EVIDENCE.zip` (root `engine/`)**
- `engine/problems/<project>/` for theorem statements, DGR frontiers, goal/result/certificate/replay JSON, adversarial counterchecks, and research logs with real continuing value.
- `engine/certification/` and `engine/tests/` for reproducible held-out exams, verification fixtures, certificates, and manually initiated test files.
- Source and technical provenance documents (`engine/sources/`, historical non-runtime scripts, mathematical method records) are filed here. Do not inject research files into the runtime ZIP.
- In every newly published DUD report state the quantified proposition, proof scope, underlying certificate, independent replay outcome, parent dependency, and what remains open. A written proof is not a native-formalized universal theorem unless independently checked as such.

**HISTORY / SOURCE AUTHORITY — original full canonical checkpoint plus the cold-history map**
- The original three-part canonical `MATH_ENGINE_WORKING.zip.part-001..003` and its pinned source parent archives constitute immutable historical recovery authority. They already contain all eleven G/E checkpoints, original full parent databases and original Logic Cipher source candidates.
- Do not republish duplicate full snapshots or parent ZIPs after each turn. Rehydrate cold material from canonical archive only when a legacy certification needs it; no assumption that lean runtime has full history locally.
- Separate research/historical evidence is preserved, not deleted. Standalone parent engines and Victor/UMERT remain untouched.

**SCRATCH — local working directory only**
- Interim goal drafts, extraction caches, incomplete witnesses, `*.sqlite-wal`, `*.sqlite-shm`, `.pyc`, temporary logs, unfinished packages, and failed generated candidates stay outside the persistent runtime. Delete *only* regenerable scratch once recoverability is established.

## Every engineering turn — strict publication steps

1. Recover pinned core and research archives; reconstruct cold history only if required. Check manifest hashes and N/R/H ledger revision.
2. Put active code and proven new learned data in Core; put independently replayable mathematical evidence in Research. Never put `engine/problems`, old ZIPs, or logs in Core.
3. Continue **one cumulative executable patch** against the currently specified canonical base. Carry all previous overlays; distinguish `runtime` and `research` target paths in the patch inventory. Old base-compatible `engine/problems/...` overlays are routed into the Research archive, not copied into the lean Core.
4. Before publication, check source and data hashes, independently replay actual new and historical certificates using bounded foreground invocations, check SQLite integrity/foreign keys, and compare each archive's inventory to this contract.
5. Publish the cumulative patch **once at end of changed turn**, with an updated frontier. Refresh separate Core or Research archives only when their respective contents change and their new versions have been independently verified. Never update cold History solely to store a research certificate.
6. Update Library `START_HERE.md` and the deployment manifest if any authoritative archive or base changes. State the current exact base/patch digests. Do not create parallel dated snapshot stacks.
7. If nothing is established, **do not** upload an empty patch.

## Source trust and limitations

The compact Core uses exact original bytes for logic and calculation checker code. Its admitted FOL database has only the original 49 `metadata` rows and 21 admitted `fol_h_rules` rows, with the table digests pinned in the compact loader. It intentionally omits 153,357 unpromoted source candidates from the runtime, without deleting them from the unchanged full parent archive held in cold History. Full historical qualification and legacy CLI commands that read `engine/history` or `engine/certification` require rehydrating those folders first. A compact functional smoke check is not a claim of complete production-regression equivalence.

## Current proof frontier

DUD-62 is the latest scoped closure. DUD-63 remains OPEN: prove every residual prime admits a Type-I/Type-II divisor witness, or a genuine descent/refutation. Erdős–Straus is UNPROVED. Do not revive obsolete older-base patches.
