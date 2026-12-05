# Contributing to Math Engine v2.1 (Humans & AI Agents)

Contributions of new exact mathematical capabilities, faster Rust algorithms, Lean 4 Core emitters, and adversarial tamper tests are welcome.

## Non-Negotiable Bar for Any Contribution
1. **Strict Solver / Checker Separation:** Every new mathematical operation MUST have an independent, zero-import `v0` checker (`checker.py`) that verifies the mathematical claim from scratch without importing the solver.
2. **Zero Floats in Exact Proofs:** All certificates must use exact `int`, `[num, den]` rationals, or dyadic `{"m", "e"}` enclosures.
3. **Zero Hallucinated Certainty (`ECHR = 0.0%`):** Bounded searches or incomplete decision procedures must return `UNRESOLVED` / `OPEN`, never `PROVED`.
4. **Mandatory Hostile Rehashed Tamper Controls:** Every new capability or extension must ship tests that corrupt a certificate's claim/witness, recompute a valid `sha256`, and prove the checker still rejects with `SOURCE_UNTRUSTED`.
5. **100% Green Verification Gate:** Run `python scripts/verify_all.py` and confirm `overall_status == "PASS"` before opening a pull request.

## Fastest Path: Add an Audited Extension
Read **[LLM_EXTENSION_DEVELOPMENT_GUIDE.md](LLM_EXTENSION_DEVELOPMENT_GUIDE.md)** and run:
```bash
python scripts/scaffold_extension.py <your_op> --description "Exact ..."
# Implement checker.py, solver.py, and test_extension.py
python scripts/verify_extension.py extensions/<your_op>
python scripts/verify_all.py
```

## License
By contributing, you agree that your contributions will be licensed under the [Apache License 2.0](LICENSE).
