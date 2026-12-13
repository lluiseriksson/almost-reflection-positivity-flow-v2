# Finite-Lattice Reflection Positivity, Gradient-Flow Breakdown, and Quantitative Almost Reflection Positivity via Discrete Heat-Kernel Localization

**Record:** `ARR-2026-6GVNY9YDSY8V9B86` (Version 2)  
**Author:** Lluis Eriksson, Independent Researcher, Östersund, Sweden (`editor@airr.science`)  
**Canonical Manuscript:** `paper.pdf` (14 pp., A4, SHA-256 `5188ee41c961ea32e1f62032bf3934f86de6a0d51cc14d052be9e76ae42fa49e`)

## Scope & Explicit Retraction of Version 1

This repository contains the complete, self-contained, formally verified Version 2 reconstruction of `ARR-2026-6GVNY9YDSY8V9B86`. All unproved four-dimensional continuum Yang--Mills, nonlinear Wilson-flow, and Osterwalder--Schrader reconstruction assertions from Version 1 are **explicitly retracted** (Section 1 and Table 1 of `paper.pdf`). Zero Millennium mass-gap or continuum claims are asserted.

## Five Formally Mechanized Pillars (85 Audited Lean 4.36.0 Theorems)

1. **`lean/ReflectionPositivityAlgebra.lean` (29 audited theorems):** Algebraic Cauchy--Schwarz and Schur test over any linearly ordered field `K`; link-plane and site-plane reflection involutions; exact cross-plane block characterization of strict RP; positive finite-rank transfer RP; closed-form massive propagator RP and exact $\rho^2$ time-shift contraction; ultralocal RP; OS Cauchy--Schwarz and null-space radical; universal half-space splitting identity; exact preservation of strict RP under arbitrary and iterated purely spatial smearing on finite space-time cylinders.
2. **`lean/TimeCrossingBreakdown.lean` (16 audited theorems):** Symmetry, $\Theta$-commutation, mass conservation, and $\ell^2$-contraction of 1D Neumann heat flow $G_\tau$; exact single-spillover quadratic identity $\rho A^2 + 2AB + \rho B^2$; universal parametric single-step RP breakdown $-2(1-\rho)\tau^2 < 0$ for every $M \ge 2, 0 < \rho < 1, 0 < \tau \le 1/2$; universal ultralocal breakdown $-4\tau^2 < 0$; concrete rational/integer witnesses ($9/8 \to -25/16$, $0 \to -1/4$, periodic wrap-around breakdown, and $R=2$ multi-step transition $+961/512 \to -9/4$).
3. **`lean/DiscreteHeatKernelLocalization.lean` (18 audited theorems):** Finite-speed exact strict RP preservation ($m < R$ Neumann, $m \le d$ repaired two-sided periodic buffer); $m$-step transition matrix $P_\tau^m$ symmetry and non-negativity; exact finite-volume Neumann superharmonic $\cosh$-tilting eigen-inequality at every site including both boundaries; universal algebraic Chernoff almost-RP bound $-4 C_W \lambda^{-R} M(\lambda,\tau)^m \|f\|_2^2$; ballistic $\lambda=2$ specialization; transcendental-free Gaussian-exponent dyadic decay $-4 C_W 2^{-b}\|f\|_2^2$ ($b r \le R$, $m \le b s$, $18 s \tau \le r^2$).
4. **`lean/SpectralGapAndGhostObstructions.lean` (10 audited theorems):** Coercivity survival ($\varepsilon < \mu$), symmetric two-sided Rayleigh distortion envelope, sharp gap-survival threshold $\varepsilon + \varepsilon_T < (1-\gamma)\mu$, Gaussian-localization floor bridge, parametric tachyonic gap-closing obstruction ($\varepsilon < \mu$ yet $R_\varepsilon > 1$), parametric negative-norm ghost obstruction ($\varepsilon > \mu$), unconditional OS Cauchy--Schwarz failure under any ghost mode, and concrete three-regime rational witnesses.
5. **`lean/VersionOneDefectAudit.lean` (12 audited theorems):** Machine-checked refutations and repaired finite-lattice counterparts for all six Version 1 structural defects B, C, D, E, F, and G.

## Reproducing All Checks

```bash
# 1. Standalone Zero-Mathlib Lean 4.36.0 build (-DwarningAsError=true) & 85-theorem axiom audit
lake build
lake env lean lean/AuditAxioms.lean

# 2. AST zero-float guard, exact rational/SymPy verification (5/5 suites), and pytest -W error (7/7)
python3 src/verify_zero_float.py
pytest -v -W error tests/
```
