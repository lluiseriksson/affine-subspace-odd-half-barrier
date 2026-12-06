#!/usr/bin/env python3
"""
scripts/make_figures.py
Generates publication-grade 2-panel Computer Modern figure for Cycle 39 (ARR-2026-6FHCM1TDVP3RGGQ4):
  - Panel (a): Shattering Xu's 1/2 odd-weight upper barrier across dimension d = 3..12,
    plotting Xu's 1/2 line, Theorem 1 universal closed-form B(eps_d) -> 7(6-sqrt(2))/68 = 0.472066...,
    Theorem 3 & 4 sharper s = 3 upper bounds (0.48349 at d=3, 0.46142 at d=4, 0.46621 asymptotic),
    and the narrowed universal odd-s window [0.326186, 0.472067] combined with Cycle 38.
  - Panel (b): Exact F_2^4 hyperplane-count function c_{3,3}(k) vs the Parity-Sum Lemma caps
    (1/2 + eps/2 at k=6; 1/4 + eps/4 for all other even k) and the Sturm-certified degree-4
    dominating polynomial P_{3,3}(k) proving lambda*(3, 3) <= 0.48349.
"""
from math import comb, sqrt
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def B_exact(d: int) -> float:
    eps = 1.0 / ((1 << (d + 1)) - 1)
    return (7.0 + 3.0 * eps) / (2.0 * (6.0 + 6.0 * eps + sqrt(2.0 * (1.0 - 3.0 * eps) * (1.0 - 7.0 * eps))))


def c_dk(d: int, k: int) -> float:
    v = 1.0
    for i in range(k + 1, d + 1):
        v *= 1.0 - 2.0 ** (-i)
    return v


def main():
    out = Path("figures")
    out.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 9.5,
        "axes.titlesize": 10.3,
        "axes.labelsize": 9.5,
        "legend.fontsize": 7.6,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
    })

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.45), dpi=300)

    # Panel (a): Narrowing the universal odd-s affine-flat window across d = 3..12
    ds = np.arange(3, 13)
    b_univ = [B_exact(int(d)) for d in ds]
    b_inf = 7.0 * (6.0 - sqrt(2.0)) / 68.0
    q_opt = 0.747
    lb_c38 = [
        (27.0 / 64.0) * c_dk(3, 2) if d == 3
        else 3.5 * c_dk(int(d), 3) * (q_opt ** 3) * (1.0 - q_opt) * (1.0 + (1.0 - q_opt) ** 4)
        for d in ds
    ]
    c_d_prior = [c_dk(int(d), 0) for d in ds]

    ax1.axhline(0.5, color="#d62728", linestyle="--", linewidth=1.4, label=r"Prior UB (Xu 2026): $1/2 = 0.5000$")
    ax1.axhline(b_inf, color="#1f77b4", linestyle=":", linewidth=1.1,
                label=r"Thm. 1 limit $B(0) = \frac{7(6-\sqrt{2})}{68} \approx 0.4721$")
    ax1.plot(ds, b_univ, "o-", color="#1f77b4", markersize=5.0, linewidth=1.7,
             label=r"Thm. 1 universal UB $B(\varepsilon_d)$ (all odd $s$)")
    ax1.scatter([3, 4], [0.48349, 0.46142], marker="D", s=44, color="#2ca02c", zorder=5,
                label=r"Thm. 3 Sturm UB ($s{=}3$): $0.48349$, $0.46142$")
    ax1.axhline(0.46621, color="#2ca02c", linestyle="-.", linewidth=1.0, alpha=0.85,
                label=r"Thm. 4 limit ($s{=}3$): $\leq 0.46621$")
    ax1.plot(ds, lb_c38, "^-", color="#9467bd", markersize=4.5, linewidth=1.3,
             label=r"Eriksson [5] universal LB ($> 0.326186$)")
    ax1.plot(ds, c_d_prior, "s:", color="#8c564b", markersize=3.8, linewidth=1.1, alpha=0.8,
             label=r"Prior LB $c_d \to c_\infty \approx 0.2888$")
    ax1.fill_between(ds, lb_c38, b_univ, color="#1f77b4", alpha=0.09)

    ax1.annotate(r"$d{=}3$: $B(\frac{1}{15}) \approx 0.4916$", xy=(3, b_univ[0]), xytext=(4.3, 0.509),
                 fontsize=7.6, color="#1f77b4",
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=0.8))
    ax1.annotate(r"$\lambda^*(4,3) \leq 0.46142$", xy=(4, 0.46142), xytext=(4.8, 0.436),
                 fontsize=7.6, color="#2ca02c",
                 arrowprops=dict(arrowstyle="->", color="#2ca02c", lw=0.8))

    ax1.set_title(r"(a) Universal Odd-Weight Affine Window vs. Dimension $d$")
    ax1.set_xlabel(r"Dimension $d$")
    ax1.set_ylabel(r"Bounds on $\lambda^*(d, s)$ ($s$ odd)")
    ax1.set_xticks(ds)
    ax1.set_ylim(0.275, 0.530)
    ax1.grid(True, alpha=0.25, linewidth=0.6)
    ax1.legend(loc="center right", bbox_to_anchor=(0.99, 0.44), frameon=True, framealpha=0.94, fontsize=7.2)

    # Panel (b): Exact F_2^4 c_{3,3}(k) vs Parity-Sum cap and Sturm degree-4 polynomial P_{3,3}(k)
    ks = np.arange(0, 13)
    c33 = np.array([0, 0, 0, 3, 8, 12, 16, 14, 8, 6, 2, 1, 0], dtype=float) / 30.0
    y33 = [0.0, 132733 / 1e6, 357 / 1e6, -3309 / 2e5, 2083 / 5e5]
    k_dense = np.linspace(0.0, 12.0, 241)
    p_dense = (y33[1] * k_dense
               + y33[2] * k_dense * (k_dense - 1) / 2.0
               + y33[3] * k_dense * (k_dense - 1) * (k_dense - 2) / 6.0
               + y33[4] * k_dense * (k_dense - 1) * (k_dense - 2) * (k_dense - 3) / 24.0)
    p_pts = [y33[1]*k + y33[2]*comb(k, 2) + y33[3]*comb(k, 3) + y33[4]*comb(k, 4) for k in range(13)]

    colors = ["#1f77b4" if (k % 2 == 0 and k != 6) else ("#d62728" if k == 6 else "#ff7f0e") for k in ks]
    ax2.bar(ks, c33, width=0.62, color=colors, alpha=0.82, edgecolor="#333333", linewidth=0.6,
            label=r"Exact $c_{3,3}(k)$ (red: $k{=}6$; blue: other even; orange: odd)")
    ax2.plot(k_dense, p_dense, "-", color="#2ca02c", linewidth=1.8,
             label=r"Sturm cert. $P_{3,3}(k)$ ($\max_\alpha \mathbb{E}[P_{3,3}] < 0.48349$)")
    ax2.scatter(ks, p_pts, color="#2ca02c", s=22, zorder=5)
    ax2.axhline(16 / 30.0, color="#d62728", linestyle=":", linewidth=1.0,
                label=r"Lemma 5 cap at $k{=}2s$: $\frac{8}{15} \approx 0.5333$")
    ax2.axhline(8 / 30.0, color="#1f77b4", linestyle="--", linewidth=1.0,
                label=r"Lemma 5 cap at even $k \neq 2s$: $\frac{4}{15} \approx 0.2667$")

    ax2.annotate(r"$k{=}6$: $\frac{16}{30}$", xy=(6, 16/30), xytext=(7.8, 0.545),
                 fontsize=7.6, color="#d62728",
                 arrowprops=dict(arrowstyle="->", color="#d62728", lw=0.8))
    ax2.annotate(r"Even $k \neq 6$ capped at $\frac{8}{30}$", xy=(8, 8/30), xytext=(9.4, 0.385),
                 fontsize=7.3, color="#1f77b4",
                 arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=0.8))

    ax2.set_title(r"(b) Exact $\mathbb{F}_2^4$ Profile $c_{3,3}(k)$ and Degree-4 Certificate $P_{3,3}(k)$")
    ax2.set_xlabel(r"Intersection size $k = |A \cap H|$ in a random $4$-flat $H$")
    ax2.set_ylabel(r"Max fraction of $3$-subflats with size $3$")
    ax2.set_xticks(ks)
    ax2.set_ylim(0.0, 0.77)
    ax2.grid(True, alpha=0.25, linewidth=0.6)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=7.3)

    fig.tight_layout(pad=1.2)
    fig.savefig(out / "fig_odd_half_barrier.pdf", bbox_inches="tight")
    fig.savefig(out / "fig_odd_half_barrier.png", dpi=300, bbox_inches="tight")
    print("Saved figures/fig_odd_half_barrier.{pdf,png}")


if __name__ == "__main__":
    main()
