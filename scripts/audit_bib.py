#!/usr/bin/env python3
"""Verify manuscript/references.bib against BibTeX (amsalpha.bst) and active citations."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parent.parent
MS_DIR = REPO_DIR / "manuscript"
BIB_PATH = MS_DIR / "references.bib"


def _strip_tex_comments(text: str) -> str:
    out = []
    for line in text.splitlines():
        i = 0
        while i < len(line):
            if line[i] == "\\" and i + 1 < len(line):
                i += 2
                continue
            if line[i] == "%":
                line = line[:i]
                break
            i += 1
        out.append(line)
    return "\n".join(out)


def collect_active_tex_files(ms_dir: Path) -> list[Path]:
    main_tex = (ms_dir / "main.tex").resolve()
    visited: list[Path] = []
    seen: set[Path] = set()

    def walk(path: Path) -> None:
        ap = path.resolve()
        if ap in seen:
            return
        seen.add(ap)
        visited.append(ap)
        cleaned = _strip_tex_comments(ap.read_text(encoding="utf-8"))
        for m in re.finditer(r"\\(?:input|include)\{([^}]+)\}", cleaned):
            target = m.group(1).strip()
            if not target.endswith(".tex"):
                target += ".tex"
            cand = (ms_dir / target).resolve()
            if cand.is_file():
                walk(cand)

    walk(main_tex)
    return visited


def collect_citations() -> set[str]:
    cited: set[str] = set()
    for tf in collect_active_tex_files(MS_DIR):
        cleaned = _strip_tex_comments(tf.read_text(encoding="utf-8"))
        for m in re.finditer(r"\\(?:no)?cite(?:\[[^\]]*\])?\{([^}]+)\}", cleaned):
            for key in m.group(1).split(","):
                if key.strip():
                    cited.add(key.strip())
    return cited


def collect_bib_keys() -> list[str]:
    text = BIB_PATH.read_text(encoding="utf-8")
    return re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", text)


def audit_bib_with_bibtex() -> int:
    if not BIB_PATH.is_file():
        print(f"Missing {BIB_PATH}", file=sys.stderr)
        return 1

    bib_keys = collect_bib_keys()
    if len(bib_keys) != len(set(bib_keys)):
        seen: set[str] = set()
        dups = sorted({k for k in bib_keys if k in seen or seen.add(k)})
        print(f"Duplicate BibTeX keys: {dups}", file=sys.stderr)
        return 1

    cited = collect_citations()
    bib_set = set(bib_keys)
    missing = sorted(cited - bib_set)
    unused = sorted(bib_set - cited)
    if missing:
        print(f"Cited keys missing from references.bib: {missing}", file=sys.stderr)
        return 1
    if unused:
        print(f"Unused entries in references.bib: {unused}", file=sys.stderr)
        return 1

    with tempfile.TemporaryDirectory() as tmp:
        tmp_path = Path(tmp)
        shutil.copy2(BIB_PATH, tmp_path / "references.bib")
        (tmp_path / "audit.aux").write_text(
            "\\relax\n"
            "\\citation{*}\n"
            "\\bibdata{references}\n"
            "\\bibstyle{amsalpha}\n",
            encoding="utf-8",
        )
        proc = subprocess.run(
            ["bibtex", "audit"],
            cwd=tmp_path,
            capture_output=True,
            text=True,
        )
        blg = (tmp_path / "audit.blg").read_text(encoding="utf-8", errors="replace")
        warnings = [ln for ln in blg.splitlines() if ln.startswith("Warning--")]
        errors = [
            ln
            for ln in blg.splitlines()
            if "error message" in ln.lower() or ln.startswith("I ") or "Illegal" in ln
        ]
        if proc.returncode != 0 or warnings or errors:
            print("BibTeX audit found issues:", file=sys.stderr)
            for ln in errors[:20]:
                print("  ERROR:", ln, file=sys.stderr)
            for ln in warnings[:30]:
                print("  WARN: ", ln, file=sys.stderr)
            return 1

        bbl_text = (tmp_path / "audit.bbl").read_text(encoding="utf-8", errors="replace")
        n_items = len(re.findall(r"\\bibitem\[", bbl_text))
        print(
            f"BibTeX audit PASSED: {n_items} cited entries formatted cleanly by "
            f"amsalpha.bst with 0 errors and 0 warnings."
        )
        return 0


if __name__ == "__main__":
    raise SystemExit(audit_bib_with_bibtex())
