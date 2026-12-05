# CLAUDE.md — Math Engine v2.1 Instructions for Claude & MCP Agents

See **[AGENTS.md](AGENTS.md)** for the full invariant contract.

- **Doing math research?** Read **[LLM_RESEARCH_GUIDE.md](LLM_RESEARCH_GUIDE.md)** first. Use `math_countermodel_hunt` to test conjectures for counterexamples before attempting proofs, then certify lemmas via `math_ask` / `math_solve` and compose via `math_compose_dag`.
- **Adding a new mathematical operation?** Read **[LLM_EXTENSION_DEVELOPMENT_GUIDE.md](LLM_EXTENSION_DEVELOPMENT_GUIDE.md)** first. Always scaffold under `extensions/<name>/` via `python scripts/scaffold_extension.py <name>`, keep `checker.py` zero-import pure-math stdlib only, add rehashed hostile tamper controls in `test_extension.py`, and verify with `python scripts/verify_extension.py extensions/<name>`.
- **Connecting via MCP:** Point your MCP client at `python mcp_server.py`.
- **Full verification gate:** Run `python scripts/verify_all.py`.
