# Verification Report — ARR-2026-0WG9YDY5BA9S3RF4 (v2)

- **Lean 4.36.0 standalone zero-Mathlib (`Init.Grind.Ring`, `Init.Grind.Ordered` only):**
  - `lean/WilsonRGInterface.lean` compiles cleanly with `lean -DwarningAsError=true` (`0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`).
  - `lean/AuditAxioms.lean` audits all **38** headline theorems; every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **AST Zero-Float Exact Python/SymPy Verification:**
  - `src/ast_zero_float_audit.py`: `0` floating-point literals, calls, or forbidden libraries across `src/exact_verify.py` and `tests/test_wilson_rg_interface.py`.
  - `src/exact_verify.py`: `6/6` exact rational and symbolic suites verified, writing `data/exact_witnesses.json`.
  - `pytest -W error -v`: `8/8` tests pass.
- **PDF Presentation & Hygiene:**
  - `paper.pdf` compiles cleanly from `paper.tex` + `references.bib` + vector figures `figures/fig1_af_flow_and_noncollapse.pdf` and `figures/fig2_rstaple_support_and_ladder.pdf`, passes `check_pdf_presentation.py --arr-id ARR-2026-0WG9YDY5BA9S3RF4` with `0` errors, and contains `0` forbidden legacy-archive strings.
