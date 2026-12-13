#!/usr/bin/env python3
"""
Generate three publication-grade vector PDF figures for
ARR-2026-6GVNY9YDSY8V9B86 Version 2 from exact rational verification data.
"""

from fractions import Fraction
import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
DATA_PATH = REPO_ROOT / "data" / "verification_summary.json"
FIG_DIR = REPO_ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
})


def frac_to_val(s):
    return float(Fraction(s))


def make_fig1(summary):
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), constrained_layout=True)

    # Panel A: Universal single-step time-crossing RP violation -2(1-rho)tau^2
    taus = np.linspace(0.0, 0.5, 200)
    styles = [
        (0.25, r"$\rho = 1/4$", "#b91c1c", "-"),
        (0.50, r"$\rho = 1/2$", "#d97706", "--"),
        (0.75, r"$\rho = 3/4$", "#2563eb", "-."),
    ]
    for rho, lbl, col, ls in styles:
        vals = -2.0 * (1.0 - rho) * (taus ** 2)
        ax1.plot(taus, vals, color=col, linestyle=ls, linewidth=2.0, label=lbl)
    ax1.axhline(0.0, color="#1f2937", linewidth=1.0, linestyle=":")
    # Highlight exact witness at rho=1/2, tau=1/4 (-2(1/2)(1/16) = -1/16)
    ax1.scatter([0.25], [-1.0 / 16.0], color="#111827", s=42, zorder=5,
                label=r"Witness ($\tau=\frac{1}{4},\rho=\frac{1}{2}$): $-\frac{1}{16}$")
    ax1.set_title(r"(a) Single-Step Time-Crossing Violation ($f$ on $\{M, M+1\}$)")
    ax1.set_xlabel(r"Diffusion step $\tau \in [0, 1/2]$")
    ax1.set_ylabel(r"$\langle \Theta(G_\tau f), K_\rho(G_\tau f) \rangle$")
    ax1.set_xlim(0.0, 0.51)
    ax1.set_ylim(-0.42, 0.04)
    ax1.grid(alpha=0.25)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel B: Spatial smearing preservation vs. R=2 multi-step & periodic wrap breakdown
    sp_vals = summary["suite1_rp_algebra_and_spatial"]["cylinder_spatial_smear_os_values"]
    labels = [
        "Spatial\n$m=0$",
        "Spatial\n$m=1$",
        "Spatial\n$m=2$",
        "Spatial\n$m=3$",
        "Time $R=2$\n$m=1$ (<R)",
        "Time $R=2$\n$m=2$ (=R)",
        "Per. Wrap\n$m=1$",
    ]
    heights = [
        frac_to_val(sp_vals["m=0"]) / 10.0,   # scaled by 1/10 for visual comparability
        frac_to_val(sp_vals["m=1"]) / 10.0,
        frac_to_val(sp_vals["m=2"]) / 10.0,
        frac_to_val(sp_vals["m=3"]) / 10.0,
        frac_to_val("961/512"),
        frac_to_val("-9/4"),
        frac_to_val("-1/4"),
    ]
    colors = ["#047857", "#059669", "#10b981", "#34d399", "#0284c7", "#dc2626", "#991b1b"]
    xs = np.arange(len(labels))
    bars = ax2.bar(xs, heights, color=colors, width=0.64, edgecolor="#111827", linewidth=0.6)
    ax2.axhline(0.0, color="#111827", linewidth=1.0)
    ax2.set_xticks(xs)
    ax2.set_xticklabels(labels, fontsize=7.8)
    ax2.set_ylabel(r"OS quadratic form (spatial scaled $\times 10^{-1}$)")
    ax2.set_title("(b) Exact Spatial RP Preservation vs. Time-Crossing Breakdown")
    ax2.set_ylim(-2.85, 2.75)
    ax2.grid(axis="y", alpha=0.25)
    annot_texts = [
        r"$+1.86$",
        r"$+1.00$",
        r"$+0.75$",
        r"$+0.55$",
        r"$+\frac{961}{512}$",
        r"$-\frac{9}{4}$",
        r"$-\frac{1}{4}$",
    ]
    for bar, txt in zip(bars, annot_texts):
        y = bar.get_height()
        va = "bottom" if y >= 0 else "top"
        dy = 0.08 if y >= 0 else -0.10
        ax2.text(bar.get_x() + bar.get_width() / 2.0, y + dy, txt,
                 ha="center", va=va, fontsize=7.6, fontweight="bold")

    fig.savefig(FIG_DIR / "fig1_spatial_vs_time_crossing_rp.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2(summary):
    rows = summary["localization_table"]
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), constrained_layout=True)

    # Panel A: Exact leakage mass vs buffer R for m = 4, 8, 12, 16 (2M = 32, tau = 1/4)
    ms = [4, 8, 12, 16]
    cols = {4: "#0284c7", 8: "#059669", 12: "#d97706", 16: "#dc2626"}
    for m in ms:
        sub = [r for r in rows if r["m"] == m]
        Rs = [r["R"] for r in sub]
        vals = [frac_to_val(r["exact_max_leakage"]) for r in sub]
        # Plot strictly positive entries on log scale; mark exact 0 finite-speed horizon
        pos_R = [R for R, v in zip(Rs, vals) if v > 0]
        pos_V = [v for v in vals if v > 0]
        ax1.semilogy(pos_R, pos_V, marker="o", linewidth=1.8, markersize=4.5,
                     color=cols[m], label=f"Exact leakage ($m={m}$)")
    ax1.set_title(r"(a) Exact Cross-Plane Leakage ($2M=32,\ \tau=\frac{1}{4}$)")
    ax1.set_xlabel(r"Buffer distance $R$ from reflection hyperplane")
    ax1.set_ylabel(r"$\max_{j \geq M+R-1} \sum_{i<M} P^m_{i,j}$ (log scale)")
    ax1.set_xlim(0.5, 12.5)
    ax1.set_ylim(1e-8, 2.0)
    ax1.grid(True, which="both", alpha=0.22)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # Panel B: Exact leakage vs. proved finite-volume cosh-Chernoff, ballistic lam=2, and Gaussian 2^{-b} at m=8
    m_fix = 8
    tau = 0.25
    sub = [r for r in rows if r["m"] == m_fix]
    Rs = [r["R"] for r in sub]
    exact_v = [frac_to_val(r["exact_max_leakage"]) for r in sub]
    ball_v = [frac_to_val(r["ballistic_lam2_bound"]) for r in sub]

    # Optimal algebraic tilt lam > 1 minimizing 2 * lam^{-R} * M(lam, tau)^m
    opt_chern = []
    for R in Rs:
        lams = np.linspace(1.02, 8.0, 500)
        mgf = 1.0 + tau * (lams + 1.0 / lams - 2.0)
        vals = 2.0 * (lams ** (-R)) * (mgf ** m_fix)
        opt_chern.append(float(np.min(vals)))

    pos_R = [R for R, v in zip(Rs, exact_v) if v > 0]
    pos_V = [v for v in exact_v if v > 0]
    ax2.semilogy(pos_R, pos_V, marker="o", color="#111827", linewidth=2.1, markersize=5,
                 label=r"Exact cross-plane leakage ($m=8$)")
    ax2.semilogy(Rs, opt_chern, marker="s", linestyle="--", color="#2563eb", linewidth=1.8, markersize=4.5,
                 label=r"Cosh-Chernoff $\min_{\lambda>1} 2\lambda^{-R} M(\lambda,\tau)^m$")
    ax2.semilogy(Rs, ball_v, marker="^", linestyle="-.", color="#d97706", linewidth=1.7, markersize=4.5,
                 label=r"Ballistic ($\lambda=2$): $2 \cdot 2^{-R}(1+\tau/2)^m$")
    ax2.axvline(m_fix + 0.5, color="#059669", linestyle=":", linewidth=1.6,
                label=r"Finite-speed horizon ($R > m$: exact $0$)")
    ax2.set_title(r"(b) Proved Finite-Volume Chernoff Envelopes ($m=8,\ \tau=\frac{1}{4}$)")
    ax2.set_xlabel(r"Buffer distance $R$")
    ax2.set_ylabel("Cross-plane mass / upper bound")
    ax2.set_xlim(0.5, 12.5)
    ax2.set_ylim(1e-7, 10.0)
    ax2.grid(True, which="both", alpha=0.22)
    ax2.legend(loc="lower left", fontsize=7.6, frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig2_chernoff_gaussian_localization.pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 3.85), constrained_layout=True)

    # Panel A: Phase diagram in (eps/mu, eps_T/mu) plane for gamma = 1/2
    gamma = 0.5
    x = np.linspace(0.0, 1.65, 300)
    # Safe region: x >= 0, y >= 0, x + y < 1 - gamma = 0.5
    x_safe = np.linspace(0.0, 1.0 - gamma, 100)
    ax1.fill_between(x_safe, 0.0, (1.0 - gamma) - x_safe, color="#bbf7d0", alpha=0.85,
                     label=r"Safe: $\varepsilon+\varepsilon_T < (1-\gamma)\mu$ ($\gamma_{\mathrm{eff}}<1$)")
    # Tachyonic region: 0 <= x < 1 and x + y >= 1 - gamma
    x_tach = np.linspace(0.0, 1.0, 150)
    y_low = np.maximum(0.0, (1.0 - gamma) - x_tach)
    ax1.fill_between(x_tach, y_low, 1.0, color="#fde68a", alpha=0.82,
                     label=r"Tachyonic: $\varepsilon<\mu$, $\varepsilon+\varepsilon_T \geq (1-\gamma)\mu$")
    # Ghost region: x >= 1
    ax1.fill_between([1.0, 1.65], 0.0, 1.0, color="#fecaca", alpha=0.85,
                     label=r"Ghost: $\varepsilon > \mu$ ($\langle v, G_\varepsilon v\rangle < 0$)")

    ax1.plot(x_safe, (1.0 - gamma) - x_safe, color="#047857", linewidth=1.8)
    ax1.axvline(1.0, color="#b91c1c", linewidth=2.0, linestyle="--")

    # Plot the three concrete rational witnesses (mu = 1/4, gamma = 1/2):
    # Safe: eps/mu = 1/4, epsT/mu = 1/8
    # Tachyonic: eps/mu = 1/4, epsT/mu = 1/2
    # Ghost: eps/mu = 3/2, epsT/mu = 0
    ax1.scatter([0.25], [0.125], color="#065f46", s=55, zorder=6, edgecolor="white", linewidth=0.8)
    ax1.annotate(r"Safe ($\gamma_{\mathrm{eff}}=\frac{5}{6}$)", (0.25, 0.125),
                 xytext=(0.06, 0.04), fontsize=7.8, fontweight="bold", color="#065f46")
    ax1.scatter([0.25], [0.50], color="#92400e", s=55, zorder=6, edgecolor="white", linewidth=0.8)
    ax1.annotate(r"Tachyonic ($\gamma_{\mathrm{eff}}=\frac{4}{3}$)", (0.25, 0.50),
                 xytext=(0.31, 0.56), fontsize=7.8, fontweight="bold", color="#92400e")
    ax1.scatter([1.50], [0.0], color="#991b1b", s=55, zorder=6, edgecolor="white", linewidth=0.8, clip_on=False)
    ax1.annotate(r"Ghost ($-\frac{1}{8}<0$)", (1.50, 0.0),
                 xytext=(1.04, 0.16), fontsize=7.8, fontweight="bold", color="#991b1b",
                 arrowprops=dict(arrowstyle="->", color="#991b1b", lw=0.9, shrinkA=0, shrinkB=4))

    ax1.set_title(r"(a) Three-Regime Spectral Phase Diagram ($\gamma = 1/2$)")
    ax1.set_xlabel(r"Normalized Gram defect $\varepsilon / \mu$")
    ax1.set_ylabel(r"Normalized transfer defect $\varepsilon_T / \mu$")
    ax1.set_xlim(0.0, 1.65)
    ax1.set_ylim(-0.04, 0.98)
    ax1.legend(loc="upper right", fontsize=7.2, frameon=True, framealpha=0.94)

    # Panel B: Two-sided Rayleigh distortion envelope vs eps/mu (with eps_T = eps / 2)
    r = np.linspace(0.0, 0.82, 200)
    upper = gamma + (gamma * r + 0.5 * r) / (1.0 - r)
    lower = gamma - (gamma * r + 0.5 * r) / (1.0 - r)
    ax2.fill_between(r, lower, upper, color="#dbeafe", alpha=0.85, label="Proved two-sided distortion band")
    ax2.plot(r, upper, color="#dc2626", linewidth=2.0, label=r"Upper bound $\gamma + \frac{\gamma\varepsilon + \varepsilon_T}{\mu - \varepsilon}$")
    ax2.plot(r, lower, color="#2563eb", linewidth=2.0, linestyle="--", label=r"Lower bound $\gamma - \frac{\gamma\varepsilon + \varepsilon_T}{\mu - \varepsilon}$")
    ax2.axhline(1.0, color="#991b1b", linestyle=":", linewidth=1.4, label=r"Gap-closure threshold $R_\varepsilon = 1$")
    ax2.axhline(gamma, color="#047857", linestyle="-.", linewidth=1.2, label=r"Unperturbed physical $\gamma = 1/2$")
    # Threshold crossing at r + 0.5 r = 0.5 => r = 1/3
    ax2.axvline(1.0 / 3.0, color="#92400e", linestyle=":", linewidth=1.3)
    ax2.text(1.0 / 3.0 + 0.02, -0.75, r"Sharp threshold" + "\n" + r"$\varepsilon/\mu = 1/3$",
             fontsize=7.6, color="#92400e", fontweight="bold")
    ax2.set_title(r"(b) Two-Sided Rayleigh Envelope ($\gamma=\frac{1}{2},\ \varepsilon_T=\frac{1}{2}\varepsilon$)")
    ax2.set_xlabel(r"Normalized Gram defect $\varepsilon / \mu$")
    ax2.set_ylabel(r"Perturbed transfer ratio $R_\varepsilon(v)$")
    ax2.set_xlim(0.0, 0.84)
    ax2.set_ylim(-1.2, 2.2)
    ax2.grid(alpha=0.25)
    ax2.legend(loc="upper left", fontsize=7.3, frameon=True, framealpha=0.92)

    fig.savefig(FIG_DIR / "fig3_spectral_gap_and_ghost_phase_diagram.pdf", bbox_inches="tight")
    plt.close(fig)


def main():
    summary = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    make_fig1(summary)
    make_fig2(summary)
    make_fig3()
    print("Generated 3 vector PDF figures in", FIG_DIR)


if __name__ == "__main__":
    main()
