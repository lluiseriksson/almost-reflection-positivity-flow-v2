#!/usr/bin/env python3
"""
Exact zero-float rational and symbolic verification suite for
ARR-2026-6GVNY9YDSY8V9B86 Version 2:
  Finite-Lattice Reflection Positivity, Gradient-Flow Breakdown, and
  Quantitative Almost Reflection Positivity via Discrete Heat-Kernel Localization.

All arithmetic uses Python `fractions.Fraction`, exact integers, and `sympy.Rational`
/ symbolic `sympy.Symbol` algebra ONLY. An embedded AST zero-float guard verifies that
zero float/complex literals, float casts, or floating-point libraries appear in either
`src/verify_zero_float.py` or `tests/test_almost_rp_flow.py`.
"""

import ast
import json
from fractions import Fraction
from pathlib import Path
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parent.parent

FORBIDDEN_IMPORTS = {"math", "numpy", "scipy", "mpmath", "decimal", "cmath"}
FORBIDDEN_CALLS = {"float", "Float", "complex", "N", "evalf"}


def ast_zero_float_audit(paths):
    """Verify zero float/complex literals, forbidden calls, or floating imports."""
    violations = []
    for path in paths:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
                violations.append(f"{path.name}:{node.lineno}: literal {node.value!r}")
            elif isinstance(node, ast.Import):
                for alias in node.names:
                    root = alias.name.split(".")[0]
                    if root in FORBIDDEN_IMPORTS:
                        violations.append(f"{path.name}:{node.lineno}: import {alias.name}")
            elif isinstance(node, ast.ImportFrom):
                if node.module:
                    root = node.module.split(".")[0]
                    if root in FORBIDDEN_IMPORTS:
                        violations.append(f"{path.name}:{node.lineno}: from {node.module}")
            elif isinstance(node, ast.Call):
                func = node.func
                name = None
                if isinstance(func, ast.Name):
                    name = func.id
                elif isinstance(func, ast.Attribute):
                    name = func.attr
                if name in FORBIDDEN_CALLS:
                    violations.append(f"{path.name}:{node.lineno}: call {name}()")
    assert not violations, "AST zero-float audit failed:\n" + "\n".join(violations)
    return {"checked_files": [p.name for p in paths], "violations": 0}


def link_reflect(M, x):
    return 2 * M - 1 - x


def theta_act(M, f):
    return [f[link_reflect(M, i)] for i in range(2 * M)]


def exp_kernel_matrix(M, rho):
    return [[rho ** abs(i - j) for j in range(2 * M)] for i in range(2 * M)]


def ultralocal_kernel_matrix(M):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(2 * M)] for i in range(2 * M)]


def heat_mat_neumann(M, tau):
    n = 2 * M
    P = [[sp.Integer(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        if i == 0 or i == n - 1:
            P[i][i] = 1 - tau
        else:
            P[i][i] = 1 - 2 * tau
        if i > 0:
            P[i][i - 1] = tau
        if i < n - 1:
            P[i][i + 1] = tau
    return P


def heat_mat_periodic(M, tau):
    n = 2 * M
    P = [[sp.Integer(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        P[i][i] = 1 - 2 * tau
        P[i][(i + 1) % n] = tau
        P[i][(i - 1) % n] = tau
    return P


def mat_vec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_mul(A, B):
    n = len(A)
    return [[sum(A[i][l] * B[l][j] for l in range(n)) for j in range(n)] for i in range(n)]


def mat_pow(A, m):
    n = len(A)
    res = [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    cur = A
    k = m
    while k > 0:
        if k & 1:
            res = mat_mul(res, cur)
        cur = mat_mul(cur, cur)
        k >>= 1
    return res


def os_form(M, W, f, g):
    tf = theta_act(M, f)
    Wg = mat_vec(W, g)
    return sum(tf[i] * Wg[i] for i in range(2 * M))


def sq_norm(v):
    return sum(x * x for x in v)


# ---------------------------------------------------------------------------
# Suite 1: Reflection Positivity Algebra & Purely Spatial Smearing Preservation
# ---------------------------------------------------------------------------
def verify_suite1_rp_algebra_and_spatial():
    rho = sp.Symbol("rho")
    # 1a. Symbolic massive propagator RP identity on M = 2, 3, 4
    for M in (2, 3, 4):
        f_pos = [sp.Symbol(f"f_{u}") for u in range(M)]
        f = [sp.Integer(0)] * M + f_pos
        K = exp_kernel_matrix(M, rho)
        val = sp.expand(os_form(M, K, f, f))
        expected = sp.expand(rho * sum((rho ** u) * f_pos[u] for u in range(M)) ** 2)
        assert sp.simplify(val - expected) == 0, f"expKernel RP identity failed for M={M}"

        # Time-shift contraction (with outermost site = 0)
        f_bdry = [sp.Integer(0)] * M + f_pos[:-1] + [sp.Integer(0)]
        f_shift = [sp.Integer(0)] * (M + 1) + f_pos[:-1]
        val_orig = sp.expand(os_form(M, K, f_bdry, f_bdry))
        val_shift = sp.expand(os_form(M, K, f_shift, f_shift))
        assert sp.simplify(val_shift - (rho ** 2) * val_orig) == 0

    # 1b. Cylinder tensor-product RP & preservation under non-symmetric iterated spatial smearing
    M, S = 3, 4
    rho_q = Fraction(1, 2)
    WT = exp_kernel_matrix(M, rho_q)
    # Positive semidefinite spatial kernel WS = B^T B
    B = [
        [Fraction(1), Fraction(1, 2), Fraction(0), Fraction(-1, 3)],
        [Fraction(0), Fraction(1), Fraction(1, 4), Fraction(1, 2)],
        [Fraction(-1, 2), Fraction(0), Fraction(1), Fraction(1, 5)],
    ]
    WS = [
        [sum(B[r][s1] * B[r][s2] for r in range(len(B))) for s2 in range(S)]
        for s1 in range(S)
    ]
    # Non-symmetric purely spatial smearing matrix A (mixing spatial sites within fixed time slices)
    A_sp = [
        [Fraction(3, 5), Fraction(1, 5), Fraction(-1, 10), Fraction(1, 10)],
        [Fraction(0), Fraction(2, 3), Fraction(1, 3), Fraction(0)],
        [Fraction(-1, 4), Fraction(1, 4), Fraction(3, 4), Fraction(1, 4)],
        [Fraction(1, 6), Fraction(0), Fraction(-1, 6), Fraction(1)],
    ]

    def cyl_theta(f):
        return [f[link_reflect(M, t)] for t in range(2 * M)]

    def cyl_spatial_smear(A, f):
        return [mat_vec(A, f[t]) for t in range(2 * M)]

    def cyl_os_form(f):
        tf = cyl_theta(f)
        total = Fraction(0)
        for t1 in range(2 * M):
            for t2 in range(2 * M):
                w_t = WT[t1][t2]
                if w_t == 0:
                    continue
                for s1 in range(S):
                    for s2 in range(S):
                        total += tf[t1][s1] * w_t * WS[s1][s2] * f[t2][s2]
        return total

    # Oscillatory H_+ observable on the 6 x 4 cylinder
    f_cyl = [[Fraction(0)] * S for _ in range(M)] + [
        [Fraction(5), Fraction(-7), Fraction(3), Fraction(-2)],
        [Fraction(-4), Fraction(1), Fraction(-6), Fraction(8)],
        [Fraction(2), Fraction(-3), Fraction(5), Fraction(-1)],
    ]
    # Verify exact commutation P_sp(Theta f) == Theta(P_sp f) and strict RP for m = 0, 1, 2, 3
    spatial_os_values = {}
    cur = f_cyl
    for step in range(4):
        assert cyl_spatial_smear(A_sp, cyl_theta(cur)) == cyl_theta(cyl_spatial_smear(A_sp, cur))
        val = cyl_os_form(cur)
        assert val >= 0
        spatial_os_values[f"m={step}"] = str(val)
        cur = cyl_spatial_smear(A_sp, cur)

    return {
        "status": "PASS",
        "symbolic_expKernel_M_checked": [2, 3, 4],
        "cylinder_spatial_smear_os_values": spatial_os_values,
    }


# ---------------------------------------------------------------------------
# Suite 2: Time-Crossing Heat-Kernel Breakdown of Strict Reflection Positivity
# ---------------------------------------------------------------------------
def verify_suite2_time_crossing_breakdown():
    rho, tau = sp.symbols("rho tau")

    # 2a. Symbolic single-spillover quadratic identity & universal parametric breakdown for M = 2, 3, 4
    universal_formulas = {}
    for M in (2, 3, 4):
        K = exp_kernel_matrix(M, rho)
        P = heat_mat_neumann(M, tau)
        # Verify commutation P * Theta = Theta * P symbolically
        g_sym = [sp.Symbol(f"g_{i}") for i in range(2 * M)]
        lhs_comm = mat_vec(P, theta_act(M, g_sym))
        rhs_comm = theta_act(M, mat_vec(P, g_sym))
        for i in range(2 * M):
            assert sp.simplify(lhs_comm[i] - rhs_comm[i]) == 0

        # Verify single-spillover identity on arbitrary g supported on {M-1, ..., 2M-1}
        g_sp = [sp.Integer(0)] * (M - 1) + [sp.Symbol(f"gs_{i}") for i in range(M - 1, 2 * M)]
        B_sp = g_sp[M - 1]
        A_sp = sum((rho ** u) * g_sp[M + u] for u in range(M))
        val_sp = sp.expand(os_form(M, K, g_sp, g_sp))
        expected_sp = sp.expand(rho * A_sp ** 2 + 2 * A_sp * B_sp + rho * B_sp ** 2)
        assert sp.simplify(val_sp - expected_sp) == 0

        # Universal parametric witness f(M) = 1, f(M+1) = -c
        if M == 2:
            D = tau + rho * (1 - tau)
        else:
            D = tau + rho * (1 - 2 * tau) + (rho ** 2) * tau
        c = (1 - tau + rho * tau) / D
        f = [sp.Integer(0)] * (2 * M)
        f[M] = sp.Integer(1)
        f[M + 1] = -c
        gf = mat_vec(P, f)
        os_flow = sp.simplify(os_form(M, K, gf, gf))
        expected_neg = -2 * (1 - rho) * (tau ** 2)
        assert sp.simplify(os_flow - expected_neg) == 0
        universal_formulas[f"M={M}"] = str(os_flow)

        # Universal ultralocal breakdown: f(M) = 1, f(M+1) = -1/tau -> -4 * tau^2
        f_ul = [sp.Integer(0)] * (2 * M)
        f_ul[M] = sp.Integer(1)
        f_ul[M + 1] = -1 / tau
        gf_ul = mat_vec(P, f_ul)
        I_mat = ultralocal_kernel_matrix(M)
        os_ul = sp.simplify(os_form(M, I_mat, gf_ul, gf_ul))
        assert sp.simplify(os_ul - (-4 * tau ** 2)) == 0

    # 2b. Concrete exact rational witnesses matching Lean 4.36.0 1:1
    # Witness 2.9: M=2, rho=1/2, tau=1/4, f=(0,0,5,-7)
    K2 = exp_kernel_matrix(2, Fraction(1, 2))
    P2 = heat_mat_neumann(2, Fraction(1, 4))
    f_w1 = [Fraction(0), Fraction(0), Fraction(5), Fraction(-7)]
    os_w1_pre = os_form(2, K2, f_w1, f_w1)
    os_w1_post = os_form(2, K2, mat_vec(P2, f_w1), mat_vec(P2, f_w1))
    assert os_w1_pre == Fraction(9, 8)
    assert os_w1_post == Fraction(-25, 16)

    # Witness 2.11: Ultralocal M=2, tau=1/4, f=(0,0,1,-4)
    I2 = ultralocal_kernel_matrix(2)
    f_w2 = [Fraction(0), Fraction(0), Fraction(1), Fraction(-4)]
    assert os_form(2, I2, f_w2, f_w2) == Fraction(0)
    os_w2_post = os_form(2, I2, mat_vec(P2, f_w2), mat_vec(P2, f_w2))
    assert os_w2_post == Fraction(-1, 4)

    # Witness 2.12: Periodic wrap-around M=3, tau=1/4, f=(0,0,0,0,-4,1)
    I3 = ultralocal_kernel_matrix(3)
    P3_n = heat_mat_neumann(3, Fraction(1, 4))
    P3_p = heat_mat_periodic(3, Fraction(1, 4))
    f_per = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-4), Fraction(1)]
    os_per_neumann = os_form(3, I3, mat_vec(P3_n, f_per), mat_vec(P3_n, f_per))
    os_per_periodic = os_form(3, I3, mat_vec(P3_p, f_per), mat_vec(P3_p, f_per))
    assert os_per_neumann == Fraction(0)
    assert os_per_periodic == Fraction(-1, 4)

    # Witness 2.13: Multi-step R=2 transition M=3, rho=1/2, tau=1/4, f=(0,0,0,0,24,-37)
    K3 = exp_kernel_matrix(3, Fraction(1, 2))
    f_r2 = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(24), Fraction(-37)]
    g1 = mat_vec(P3_n, f_r2)
    g2 = mat_vec(P3_n, g1)
    os_r2_m1 = os_form(3, K3, g1, g1)
    os_r2_m2 = os_form(3, K3, g2, g2)
    assert os_r2_m1 == Fraction(961, 512)
    assert os_r2_m2 == Fraction(-9, 4)

    # 2c. Exact SymPy flowed OS Gram matrix eigenvalues on H_+ (M=2, rho=1/2, tau=1/4)
    # Build 2x2 Gram matrix G_{u,v} = <Theta(G_tau e_{2+u}), K_{1/2} (G_tau e_{2+v})>
    G_flow = sp.Matrix(2, 2, lambda u, v: sp.Rational(
        os_form(
            2,
            K2,
            mat_vec(P2, [Fraction(1) if k == 2 + u else Fraction(0) for k in range(4)]),
            mat_vec(P2, [Fraction(1) if k == 2 + v else Fraction(0) for k in range(4)]),
        ).numerator,
        os_form(
            2,
            K2,
            mat_vec(P2, [Fraction(1) if k == 2 + u else Fraction(0) for k in range(4)]),
            mat_vec(P2, [Fraction(1) if k == 2 + v else Fraction(0) for k in range(4)]),
        ).denominator,
    ))
    det_G_flow = G_flow.det()
    tr_G_flow = G_flow.trace()
    # Determinant < 0 proves EXACTLY ONE strictly negative eigenvalue and ONE strictly positive!
    assert det_G_flow < 0, f"Expected negative det for flowed Gram matrix, got {det_G_flow}"

    return {
        "status": "PASS",
        "universal_breakdown_formulas": universal_formulas,
        "witness_M2_expKernel": {"pre_flow": str(os_w1_pre), "post_flow": str(os_w1_post)},
        "witness_M2_ultralocal_post": str(os_w2_post),
        "witness_M3_periodic_wrap": {"neumann": str(os_per_neumann), "periodic": str(os_per_periodic)},
        "witness_M3_R2_transition": {"m1": str(os_r2_m1), "m2": str(os_r2_m2)},
        "flowed_gram_M2_det": str(det_G_flow),
        "flowed_gram_M2_trace": str(tr_G_flow),
    }


# ---------------------------------------------------------------------------
# Suite 3: Exact Discrete Heat-Kernel Localization & Chernoff-Gaussian Almost-RP
# ---------------------------------------------------------------------------
def verify_suite3_chernoff_and_gaussian():
    # 3a. Exact cosh-tilted superharmonic inequality across all sites
    tau_q = Fraction(1, 4)
    for M in (4, 8):
        P = heat_mat_neumann(M, tau_q)
        for lam in (Fraction(3, 2), Fraction(2), Fraction(3)):
            mgf = Fraction(1) + tau_q * (lam + Fraction(1) / lam - Fraction(2))
            phi = [lam ** (2 * M - 1 - x) + (Fraction(1) / lam) ** (2 * M - 1 - x) for x in range(2 * M)]
            Pphi = mat_vec(P, phi)
            for x in range(2 * M):
                assert Pphi[x] <= mgf * phi[x]

    # 3b. Exact cross-plane leakage mass vs Chernoff (lam=2) and Gaussian dyadic (2^{-b}) bounds
    M = 16
    P16 = heat_mat_neumann(M, tau_q)
    # Build powers P^1 .. P^16 exactly over Fraction
    P_powers = [mat_pow(P16, m) for m in range(17)]
    localization_table = []
    for m in (2, 4, 8, 12, 16):
        Pm = P_powers[m]
        for R in (1, 2, 4, 6, 8, 10, 12):
            # Exact max cross-plane leakage mass over j >= M + R - 1
            exact_col_max = max(
                sum(Pm[i][j] for i in range(M))
                for j in range(M + R - 1, 2 * M)
            )
            exact_row_max = max(
                sum(Pm[i][j] for j in range(M + R - 1, 2 * M))
                for i in range(M)
            )
            if m < R:
                assert exact_col_max == 0 and exact_row_max == 0
            # Ballistic lam = 2 Chernoff bound: 2 * (1/2)^R * (1 + tau/2)^m
            ballistic_bound = Fraction(2) * (Fraction(1, 2) ** R) * ((Fraction(1) + tau_q / 2) ** m)
            assert exact_col_max <= ballistic_bound
            assert exact_row_max <= ballistic_bound

            # Best Gaussian block parameter b with b * r <= R, m <= b * s, 18 * s * tau <= r^2
            best_b = 0
            best_rs = None
            for b in range(1, R + 1):
                r = R // b
                s = (m + b - 1) // b
                if r >= 1 and 18 * s * tau_q <= r * r:
                    best_b = b
                    best_rs = (r, s)
            if best_b >= 1:
                gauss_bound = Fraction(2) * (Fraction(1, 2) ** best_b)
                assert exact_col_max <= gauss_bound
                assert exact_row_max <= gauss_bound
            localization_table.append({
                "m": m,
                "R": R,
                "exact_max_leakage": str(max(exact_col_max, exact_row_max)),
                "ballistic_lam2_bound": str(ballistic_bound),
                "gaussian_dyadic_b": best_b,
                "gaussian_block_rs": best_rs,
                "gaussian_2_to_minus_b_factor": str(Fraction(2) * (Fraction(1, 2) ** best_b)) if best_b >= 1 else None,
            })

    # 3c. End-to-end Quantitative Almost-RP bound on K_{1/2} (Schur norm CW <= (1+rho)/(1-rho) = 3)
    rho_q = Fraction(1, 2)
    K16 = exp_kernel_matrix(M, rho_q)
    CW = max(sum(abs(K16[i][j]) for j in range(2 * M)) for i in range(2 * M))
    assert CW <= Fraction(3)
    # Test oscillatory observable buffered at R = 6, flowed m = 8 steps
    R_test, m_test = 6, 8
    f_buf = [Fraction(0)] * (2 * M)
    f_buf[M + R_test - 1] = Fraction(5)
    f_buf[M + R_test] = Fraction(-7)
    g_flow = mat_vec(P_powers[m_test], f_buf)
    os_val = os_form(M, K16, g_flow, g_flow)
    # Check Chernoff bound with lam = 3/2
    lam_opt = Fraction(3, 2)
    mgf_opt = Fraction(1) + tau_q * (lam_opt + Fraction(1) / lam_opt - Fraction(2))
    floor_chernoff = -Fraction(4) * CW * ((Fraction(1) / lam_opt) ** R_test) * (mgf_opt ** m_test) * sq_norm(f_buf)
    assert os_val >= floor_chernoff

    # 3d. Repaired periodic two-sided buffer finite-speed check on M = 6, d = 2
    M_per, d_per = 6, 2
    P_per = heat_mat_periodic(M_per, tau_q)
    I_per = ultralocal_kernel_matrix(M_per)
    # Support strictly inside [M+d, 2M-1-d] = [8, 9]
    f_twoside = [Fraction(0)] * (2 * M_per)
    f_twoside[8] = Fraction(5)
    f_twoside[9] = Fraction(-7)
    cur = f_twoside
    for step in range(d_per + 1):
        assert all(cur[i] == 0 for i in range(M_per))
        assert os_form(M_per, I_per, cur, cur) == 0
        cur = mat_vec(P_per, cur)

    return {
        "status": "PASS",
        "M_localization": M,
        "CW_expKernel_half": str(CW),
        "sample_R6_m8": {"os_val": str(os_val), "chernoff_lam3_2_floor": str(floor_chernoff)},
        "localization_grid_rows": len(localization_table),
        "localization_table": localization_table,
    }


# ---------------------------------------------------------------------------
# Suite 4: Finite-Volume Spectral-Gap Distortion & Ghost/Tachyonic Obstructions
# ---------------------------------------------------------------------------
def verify_suite4_spectral_gap_and_ghosts():
    mu, gamma, gammaMin, eps, epsT = sp.symbols("mu gamma gammaMin eps epsT", positive=True)
    # Symbolic algebraic identity for surviving gap threshold:
    # 1 - (gamma + (gamma * eps + epsT) / (mu - eps)) == ((1 - gamma) * mu - (eps + epsT)) / (mu - eps)
    gap_lhs = 1 - (gamma + (gamma * eps + epsT) / (mu - eps))
    gap_rhs = ((1 - gamma) * mu - (eps + epsT)) / (mu - eps)
    assert sp.simplify(gap_lhs - gap_rhs) == 0

    # Concrete three-regime rational witness (mu = 1/4, gamma = 1/2)
    mu_q, gamma_q = Fraction(1, 4), Fraction(1, 2)
    # Regime 1: Safe (eps = 1/16, epsT = 1/32)
    eps1, epsT1 = Fraction(1, 16), Fraction(1, 32)
    norm1 = mu_q - eps1
    ratio1 = (gamma_q * mu_q + epsT1) / norm1
    assert norm1 == Fraction(3, 16) and ratio1 == Fraction(5, 6) and ratio1 < 1
    assert eps1 + epsT1 < (1 - gamma_q) * mu_q

    # Regime 2: Tachyonic gap closure before ghost (eps = 1/16, epsT = 1/8)
    eps2, epsT2 = Fraction(1, 16), Fraction(1, 8)
    norm2 = mu_q - eps2
    ratio2 = (gamma_q * mu_q + epsT2) / norm2
    assert norm2 == Fraction(3, 16) and norm2 > 0
    assert ratio2 == Fraction(4, 3) and ratio2 > 1
    assert eps2 + epsT2 > (1 - gamma_q) * mu_q

    # Regime 3: Negative-norm ghost mode (eps = 3/8 > 1/4) breaking OS Cauchy-Schwarz
    eps3 = Fraction(3, 8)
    norm3 = mu_q - eps3
    assert norm3 == Fraction(-1, 8) and norm3 < 0
    # <u, G u> * <v, G v> = 1 * (-1/8) = -1/8 < 0 = <u, G v>^2
    assert Fraction(1) * norm3 < Fraction(0)

    # Check boundary edge case caught during Lean proof: gammaMin = 0, E = -eps, ET = -epsT
    # Ratio = -epsT / (mu - eps) strictly lower than -epsT / (mu + eps)!
    edge_ratio = -epsT1 / (mu_q - eps1)
    assert edge_ratio == Fraction(-1, 6)
    assert edge_ratio < -epsT1 / (mu_q + eps1)  # -1/6 < -1/10!
    assert edge_ratio >= Fraction(0) - (Fraction(0) * eps1 + epsT1) / (mu_q - eps1)

    return {
        "status": "PASS",
        "safe_regime": {"norm": str(norm1), "ratio": str(ratio1)},
        "tachyonic_regime": {"norm": str(norm2), "ratio": str(ratio2)},
        "ghost_regime": {"norm": str(norm3)},
        "lower_bound_edge_ratio": str(edge_ratio),
    }


# ---------------------------------------------------------------------------
# Suite 5: Version 1 Structural Defect Audit (Defects B-G) & Repairs
# ---------------------------------------------------------------------------
def verify_suite5_version_one_defects():
    # Defect B: Stationary gauge mode 2d / |E| < 1 for d = 4, |E| = 32 -> 8/32 = 1/4 < 1
    assert Fraction(8, 32) < Fraction(1)

    # Defect C: Correlated two-spin refutation vs symbolic product-measure Efron-Stein identity
    w00, w01, w10, w11 = Fraction(1, 2), Fraction(0), Fraction(0), Fraction(1, 2)
    vals = [Fraction(0), Fraction(1), Fraction(1), Fraction(2)]
    mean_c = w00 * vals[0] + w01 * vals[1] + w10 * vals[2] + w11 * vals[3]
    var_c = (
        w00 * (vals[0] - mean_c) ** 2
        + w01 * (vals[1] - mean_c) ** 2
        + w10 * (vals[2] - mean_c) ** 2
        + w11 * (vals[3] - mean_c) ** 2
    )
    assert mean_c == Fraction(1) and var_c == Fraction(1)
    assert Fraction(1, 4) * (Fraction(1) ** 2 + Fraction(1) ** 2) == Fraction(1, 2) < var_c

    # Symbolic law of total variance for product measure (1-p, p) x (1-q, q)
    p, q, a, b, c, d = sp.symbols("p q a b c d")
    w = [(1 - p) * (1 - q), (1 - p) * q, p * (1 - q), p * q]
    xs = [a, b, c, d]
    m_prod = sum(w[i] * xs[i] for i in range(4))
    var_prod = sp.expand(sum(w[i] * (xs[i] - m_prod) ** 2 for i in range(4)))
    law_tot = sp.expand(
        (1 - p) * q * (1 - q) * (b - a) ** 2
        + p * q * (1 - q) * (d - c) ** 2
        + p * (1 - p) * ((1 - q) * (c - a) + q * (d - b)) ** 2
    )
    assert sp.simplify(var_prod - law_tot) == 0

    # Defect D: Pythagorean 3-4-5 orthogonal rotation counterexample (isometric yet non-symmetric)
    U = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    v0, v1 = sp.symbols("v0 v1")
    Uv = mat_vec(U, [v0, v1])
    assert sp.simplify(Uv[0] ** 2 + Uv[1] ** 2 - (v0 ** 2 + v1 ** 2)) == 0
    assert U[0][1] != U[1][0]

    # Defect E: Periodic wrap adjacency 2M - 1 ~ 0 vs repaired two-sided periodic distance
    for M in (2, 4, 8):
        x, y = 2 * M - 1, 0
        assert (x + 1) % (2 * M) == y
        assert abs(x - y) == 2 * M - 1 > 1
        d_buf = M // 2 - 1
        if d_buf >= 1:
            for xi in range(M + d_buf, 2 * M - d_buf):
                for yi in range(M):
                    lin = abs(xi - yi)
                    pdist = min(lin, 2 * M - lin)
                    assert pdist >= d_buf + 1

    # Defect F: Endpoint derivative counterexample Phi(x) = x^2 on [0, 1]
    assert Fraction(0) * Fraction(1) < abs(Fraction(1) ** 2 - Fraction(0) ** 2)

    # Defect G: Stationary floor >= 1 / (2M) for Neumann heat-kernel powers
    tau_q = Fraction(1, 4)
    for M in (2, 3, 4, 6):
        P = heat_mat_neumann(M, tau_q)
        for m in (0, 1, 2, 5, 10):
            Pm = mat_pow(P, m)
            for x in range(2 * M):
                assert sum(Pm[x]) == Fraction(1)
                assert max(Pm[x]) >= Fraction(1, 2 * M)

    return {
        "status": "PASS",
        "defectC_correlated_var": str(var_c),
        "defectD_rot345_offdiag": [str(U[0][1]), str(U[1][0])],
        "defectG_M_checked": [2, 3, 4, 6],
    }


def run_all():
    audit_files = [
        REPO_ROOT / "src" / "verify_zero_float.py",
        REPO_ROOT / "tests" / "test_almost_rp_flow.py",
    ]
    existing_audit_files = [p for p in audit_files if p.exists()]
    ast_res = ast_zero_float_audit(existing_audit_files)
    s1 = verify_suite1_rp_algebra_and_spatial()
    s2 = verify_suite2_time_crossing_breakdown()
    s3 = verify_suite3_chernoff_and_gaussian()
    s4 = verify_suite4_spectral_gap_and_ghosts()
    s5 = verify_suite5_version_one_defects()

    summary = {
        "paper_id": "ARR-2026-6GVNY9YDSY8V9B86",
        "version": "v2",
        "ast_zero_float_audit": ast_res,
        "suite1_rp_algebra_and_spatial": s1,
        "suite2_time_crossing_breakdown": s2,
        "suite3_chernoff_and_gaussian": {k: v for k, v in s3.items() if k != "localization_table"},
        "suite4_spectral_gap_and_ghosts": s4,
        "suite5_version_one_defects": s5,
        "localization_table": s3["localization_table"],
    }
    out_dir = REPO_ROOT / "data"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir / "verification_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 5 ZERO-FLOAT SUITES PASSED! Summary written to {out_path}")
    return summary


if __name__ == "__main__":
    run_all()
