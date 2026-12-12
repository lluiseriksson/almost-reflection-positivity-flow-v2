# Finite-Lattice Reflection Positivity, Gradient-Flow Breakdown, and Quantitative Almost Reflection Positivity via Discrete Heat-Kernel Localization

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**Record:** `ARR-2026-6GVNY9YDSY8V9B86` | **Version:** `v2` | **Date:** 2026-12-12  
**Canonical PDF SHA-256:** `8ff209c37576078263fed3825b8f86e1cf79d4ab23fb338286458573f83da254`  
**Repository:** https://github.com/lluiseriksson/almost-reflection-positivity-flow-v2 (tag `v1.0.0`)

## Summary

Version 2 completely reconstructs `ARR-2026-6GVNY9YDSY8V9B86` on rigorous finite-lattice foundations over an arbitrary linearly ordered field $K$, while explicitly retracting all unproved four-dimensional continuum Yang--Mills, nonlinear Wilson-flow, and OS reconstruction claims from Version 1. Across five standalone zero-Mathlib Lean 4.36.0 modules (85 audited headline theorems, `-DwarningAsError=true`, 0 `sorry`, standard axioms only) and an AST-audited zero-float SymPy/pytest suite (5/5 suites, 7/7 `pytest -W error`), we prove:

1. Exact finite-lattice OS reflection positivity algebra, cross-plane block characterization, massive propagator RP and $\rho^2$ contraction, universal half-space splitting, and exact preservation of strict RP under arbitrary and iterated purely spatial smearing on finite space-time cylinders.
2. Exact single-step breakdown of strict RP under time-crossing Neumann heat-kernel diffusion $G_\tau$ via the closed-form single-spillover identity $\rho A^2 + 2AB + \rho B^2$ and the universal parametric witness $\langle \Theta(G_\tau f), K_\rho(G_\tau f)\rangle = -2(1-\rho)\tau^2 < 0$ for all $M \ge 2$, $0 < \rho < 1$, $0 < \tau \le 1/2$, together with ultralocal ($-4\tau^2$), periodic wrap-around, and $R=2$ multi-step transition witnesses.
3. Quantitative almost reflection positivity via finite-speed strict RP ($m < R$ Neumann; $m \le d$ repaired two-sided periodic torus buffer), an exact finite-volume Neumann $\cosh$-tilted superharmonic inequality, the universal algebraic Chernoff bound $-4 C_W \lambda^{-R} M(\lambda,\tau)^m \|f\|_2^2$, ballistic $\lambda=2$ decay, and transcendental-free Gaussian-exponent dyadic decay $-4 C_W 2^{-b}\|f\|_2^2$ ($18 s \tau \le r^2$).
4. Finite-volume spectral-gap distortion bounds (coercivity survival $\varepsilon < \mu$, symmetric two-sided Rayleigh band, sharp gap-survival threshold $\varepsilon + \varepsilon_T < (1-\gamma)\mu$) and sharp parametric tachyonic and negative-norm ghost obstructions breaking OS Cauchy--Schwarz.
5. Complete formal adjudication and repair of Version 1 Defects B, C, D, E, F, and G.
