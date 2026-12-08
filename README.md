# Wilson Lattice Gauge RG Interface (v2) — `ARR-2026-0WG9YDY5BA9S3RF4`

Standalone zero-Mathlib Lean 4.36.0 formalization and AST-audited zero-float exact Python/SymPy verification suite for **ARR-2026-0WG9YDY5BA9S3RF4 (Version 2)**:

> *A Mechanized, Non-Circular Renormalization-Group Interface for Wilson Lattice Gauge Correlators: Asymptotically Free Non-Collapse, Generalized $r$-Staple Support Certification, and Exact Transfer-Matrix Obstructions*
>
> **Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)
> **Canonical AIRR.SCIENCE Record:** <https://airr.science/papers/ARR-2026-0WG9YDY5BA9S3RF4/>

## Contents
- `paper.pdf`, `paper.tex`, `references.bib`, `figures/` — Self-contained v2 manuscript and vector figures.
- `lean/WilsonRGInterface.lean` & `lean/AuditAxioms.lean` — Standalone zero-Mathlib Lean 4.36.0 development (**38 audited theorems**, `-DwarningAsError=true`, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly in `[propext, Classical.choice, Quot.sound]`).
- `src/ast_zero_float_audit.py`, `src/exact_verify.py`, `tests/test_wilson_rg_interface.py`, `data/exact_witnesses.json` — AST-audited zero-float exact rational/SymPy verification suite (6 suites, 8/8 `pytest -W error`).

## Quick Verification
```bash
cd lean
lean -DwarningAsError=true -o WilsonRGInterface.olean WilsonRGInterface.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..
python src/ast_zero_float_audit.py
python src/exact_verify.py
pytest -W error -v
```
