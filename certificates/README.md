# Verification Certificates

Reproducible formal verification accompanying *Universal Relativity* via the standalone Lean 4.36.0 + Mathlib certificate package `UniversalRelativityCert` in [lean/](lean/README.md).

## Running verification

```bash
(cd certificates/lean && lake exe cache get)   # one-time Mathlib v4.36.0 cache fetch
make -C certificates verify                  # builds UniversalRelativityCert and runs all 4 audit gates
```

See [lean/README.md](lean/README.md) for the package layout and [lean/notes/lean-map.md](lean/notes/lean-map.md) for the full module and declaration index.
