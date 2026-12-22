# Manuscript Figures

The active TikZ sources share [the manuscript styles](../preamble/tikz-styles.tex).

- [Two-arch architecture overview](fig-architecture-two-arches.tex) — roadmap from the three founding principles through $\mathbb{P}(\mathfrak{sl}_2(\mathbb{R}))$ and its covers into the lattice/gauge arch and the hyperbolic/adelic arch.
- [Founding space and real forms](fig-founding-and-real-forms.tex) — $\mathbb{P}(\mathfrak{sl}_2(\mathbb{R})) = \mathcal{M}^\circ \sqcup C_0 \sqcup D^2$, crossing chords forcing complexification, and the Hermitian ball/de Sitter splitting.
- [Julia circle and cardioid](fig-julia-and-cardioid.tex) — spontaneous selection of the unique repelling Julia circle $R_* = |c|^{-1/(n-1)}$ under non-invertible covers and the degree-two hyperbolic clock law.
- [Solenoid and clock](fig-solenoid-and-clock.tex) — lifting covers to the solenoid $\Sigma = (\mathbb{R} \times \widehat{\mathbb{Z}})/\mathbb{Z}$, the real leaf $\mathbb{R}$, and the $p = 2$ linked-boundary obstruction.
- [Divisor complex](fig-divisor-complex.tex) — the divisor complex $D^\circ(N)$, the antipodal quotients $\mathbb{RP}^2 = D^\circ(210)/\iota$ and $\mathbb{RP}^3 = D^\circ(2310)/\iota$, and twisted homology.
- [Type IV comparison and lossiness](fig-typeiv-and-lossiness.tex) — compact-dual quotient, rank-24 wall-free chambers, and coarse modular/Griess lossiness obstructions.
- [Spectral singularity and modular layers](fig-spectral-singularity-and-layers.tex) — spectral singularity $L^2(\Sigma) \perp L^2(\mathbb{R}_+^\times)$ and the four-layer modular/thermal-time hierarchy into Type $\mathrm{III}_1$.
- [Ordered midpoints and gluing](fig-ordered-midpoints-and-gluing.tex) — ordered Frobenius-path midpoints and the 264-state $T(2,11)$ return-knot gluing.
- [Six phases and the fifth return](fig-roman-grid.tex) — the change from edge midpoints to cell centres and the angle that gives the golden diagonal.
- [The Penrose walk](fig-penrose-walk.tex) — the full path and the nine integer observations. The [print version](../../plots/penrose-fixed-cut-walk.pdf) marks both visits to class four between ticks.
- [$E_8$, $\mathrm{SM}_{12}$, and complementary charge](fig-e8-sm12-and-charge.tex) — $A_4 \oplus A_4 \subset E_8$ selection of $G_{\mathrm{SM}}$ ($\sin^2\theta_W = 3/8$), complementary charge $D_4$, and Chevalley lift dichotomy.
- [Kac-3 $E_8$ grading and 24-cell](fig-kac3-e8-and-24cell.tex) — order-3 Kac grading on $E_8$, $E_6 \times A_2$ chiral three-generation structure, and the 24-cell / $\mathrm{SO}(10)$ descent.
- [Hyperbolic radial gauge and 2PN separation](fig-h3-radial-and-2pn.tex) — $H^3$ radial Blaschke clock and 2PN/3PN Schwarzschild versus exponential conformal separation.
- [Wigner holonomy, Bianchi closure, and modular CP](fig-wigner-bianchi-and-modular-cp.tex) — overlapping triple Wigner holonomy, $n$-observer Bianchi closure, and $\mathrm{Mp}_2(\mathbb{Z})$ / $\Gamma_0(2)$ modular CP structure.
- [Charged honeycomb faces](fig-golden-honeycomb.tex) — the signs of eight loop products for the same cut as the Penrose walk.
- [All-places mirror resonator](fig-mirror-resonator-all-places.tex) — all-places adelic anti-collapse, finite-place mirrors, and resonance chamber structure.
- The closing [Ensō](bankei-enso.jpg) by Bankei Yōtaku (1622–1693) is a public-domain image from Wikimedia Commons.

The manuscript builds directly from the TikZ sources. To regenerate the Penrose drawing and its print version from the five grids, run `sage -python scripts/penrose_walk_figure.py --standalone` at the repository root with SageMath, pdfLaTeX and pdfcrop installed.
