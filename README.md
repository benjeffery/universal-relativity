# Universal Relativity


## Manuscript: ([universal-relativity.pdf](universal-relativity.pdf))





### Build and run

```bash
# Compile the manuscript PDF (emitted at ./universal-relativity.pdf) and flattened standalone TeX
make pdf

# Run manuscript checks (strict zero-warning PDF build, inline \leanref target verification,
# and BibTeX audit)
make check

# Build UniversalRelativityCert and run all 4 Lean 4.36.0 audit gates
# (requires elan; first run `cd certificates/lean && lake exe cache get`)
make verify
```

## Prerequisites

- **Manuscript build (`make pdf`, `make check`):** a TeX Live distribution with `pdflatex`, `bibtex`, `latexmk`, `latexpand`, `pgf`/`tikz`, `newpx`, and `tcolorbox`, plus Python 3.10+ (standard library only).
- **Lean 4 certificate package (`make verify` / `make lean`):** [`elan`](https://github.com/leanprover/elan) (automatically installs `leanprover/lean4:v4.36.0` and Mathlib `v4.36.0` via `certificates/lean/lean-toolchain` and `lake-manifest.json`).
