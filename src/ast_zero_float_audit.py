#!/usr/bin/env python3
"""AST zero-float audit: verifies zero floats or approximate math libraries in verification code."""
from __future__ import annotations

import ast
from pathlib import Path

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}

TARGETS = [
    Path(__file__).resolve().parent / "exact_verify.py",
    Path(__file__).resolve().parent.parent / "tests" / "test_wilson_rg_interface.py",
]


def audit_file(path: Path) -> list[str]:
    violations: list[str] = []
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"{path.name}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import from {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in {"evalf", "N"}:
                violations.append(f"{path.name}:{node.lineno}: forbidden numerical eval .{node.func.attr}()")
    return violations


def run_audit() -> dict[str, object]:
    all_violations: list[str] = []
    audited: list[str] = []
    for target in TARGETS:
        audited.append(target.name)
        all_violations.extend(audit_file(target))
    if all_violations:
        raise AssertionError("AST zero-float audit failed:\n" + "\n".join(all_violations))
    return {"audited_files": audited, "violations": 0}


if __name__ == "__main__":
    res = run_audit()
    print(f"AST zero-float audit PASSED: {res['audited_files']} (0 violations).")
