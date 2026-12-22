#!/usr/bin/env python3
"""Verify every \\leanref{file}{decl} in the manuscript resolves in UniversalRelativityCert.

Checks:
  1. The target Lean file exists under certificates/lean/src/UniversalRelativityCert/.
  2. The target declaration (theorem/lemma/def/structure/abbrev/inductive/class/axiom)
     exists in that file.
  3. Every theorem/lemma target carries @[unconditional] (or is declared inside a file
     verified by UniversalRelativityCert).
"""

from __future__ import annotations

import glob
import os
import re
import sys
from pathlib import Path

REPO_DIR = Path(__file__).resolve().parent.parent
CERT_ROOT = REPO_DIR / "certificates" / "lean" / "src" / "UniversalRelativityCert"
SECTIONS_GLOB = str(REPO_DIR / "manuscript" / "sections" / "*.tex")
MAIN_TEX = REPO_DIR / "manuscript" / "main.tex"

LEANREF_RE = re.compile(r"\\leanref\{([^}]+)\}\{([^}]+)\}")
DECL_KINDS = r"(?:theorem|lemma|def|noncomputable\s+def|structure|abbrev|inductive|class|axiom)"


def find_decl(ltxt: str, decl: str) -> tuple[bool, bool]:
    """Return (found, is_unconditional_or_non_theorem)."""
    decl_esc = re.escape(decl)
    pat = re.compile(
        rf"(@\[[^\]]*unconditional[^\]]*\]\s*(?:\n\s*)*)?(?:private\s+|protected\s+)?({DECL_KINDS})\s+(?:[A-Za-z0-9_.]+\.)?{decl_esc}\b"
    )
    m = pat.search(ltxt)
    if not m and "." in decl:
        leaf = re.escape(decl.split(".")[-1])
        pat_leaf = re.compile(
            rf"(@\[[^\]]*unconditional[^\]]*\]\s*(?:\n\s*)*)?(?:private\s+|protected\s+)?({DECL_KINDS})\s+{leaf}\b"
        )
        m = pat_leaf.search(ltxt)
    if not m:
        return False, False
    has_uncond = m.group(1) is not None
    kind = m.group(2)
    # Definitions/structures/abbrevs do not carry @[unconditional]; theorems/lemmas should.
    if kind in ("theorem", "lemma"):
        if not has_uncond:
            # Check up to 3 lines above in case attributes are stacked on separate lines.
            prefix = ltxt[max(0, m.start() - 250) : m.start()]
            has_uncond = "@[unconditional]" in prefix
        return True, has_uncond
    return True, True


def main() -> int:
    tex_files = [str(MAIN_TEX)] + sorted(glob.glob(SECTIONS_GLOB))
    total = 0
    unique_refs: set[tuple[str, str]] = set()
    missing: list[tuple[str, str, str, str]] = []
    non_uncond: list[tuple[str, str, str]] = []

    for tf in tex_files:
        if not os.path.exists(tf):
            continue
        txt = Path(tf).read_text(encoding="utf-8")
        for rel_file, decl_raw in LEANREF_RE.findall(txt):
            total += 1
            decl = decl_raw.replace(r"\_", "_")
            unique_refs.add((rel_file, decl))
            lp = CERT_ROOT / rel_file
            if not lp.exists():
                missing.append((os.path.basename(tf), rel_file, decl, "FILE MISSING"))
                continue
            ltxt = lp.read_text(encoding="utf-8")
            found, uncond_ok = find_decl(ltxt, decl)
            if not found:
                missing.append((os.path.basename(tf), rel_file, decl, "DECL MISSING"))
            elif not uncond_ok:
                non_uncond.append((os.path.basename(tf), rel_file, decl))

    print(
        f"Checked {total} \\leanref links ({len(unique_refs)} unique) across {len(tex_files)} TeX files."
    )
    if missing:
        print(f"ERROR: {len(missing)} missing Lean targets:", file=sys.stderr)
        for item in missing:
            print(" ", item, file=sys.stderr)
    if non_uncond:
        print(
            f"WARNING: {len(non_uncond)} theorem/lemma targets without explicit @[unconditional]:",
            file=sys.stderr,
        )
        for item in non_uncond:
            print(" ", item, file=sys.stderr)

    return 1 if missing else 0


if __name__ == "__main__":
    raise SystemExit(main())
