#!/usr/bin/env python3
"""Generate publication-grade vector PDF figures for ARR-2026-0WG9YDY5BA9S3RF4 (v2)."""
from __future__ import annotations

from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

FIG_DIR = Path(__file__).resolve().parent.parent / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "legend.fontsize": 8.2,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
})


def make_fig1() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    # Panel A: Asymptotically free running coupling g_k(n)^2 vs inverted v1 flow & partial sums
    n = 8
    ks = np.arange(0, n + 1)
    u_ir, b0 = 2.0, 1.0
    g2_v2 = 1.0 / (u_ir + b0 * (n - ks))
    # Inverted v1 logistic flow g_{k+1} = g_k (1 - beta_c g_k) starting at g_0 = 0.5, beta_c = 0.5
    g_v1 = [0.5]
    for _ in range(n):
        g_v1.append(g_v1[-1] * (1.0 - 0.5 * g_v1[-1]))
    g_v1 = np.array(g_v1)

    ax1.plot(ks, g2_v2, "o-", color="#1b4f72", lw=2.0, ms=5.2,
             label=r"v2 AF flow $g_k(8)^2 = (2 + (8-k))^{-1}$ (UV $\to$ IR $\uparrow$)")
    ax1.plot(ks, g_v1, "s--", color="#b03a2e", lw=1.6, ms=4.5,
             label=r"v1 inverted flow $g_{k+1} = g_k(1 - \frac{1}{2} g_k)$ (UV $\to$ IR $\downarrow$)")

    # Cumulative partial sum of g_k^4 for n=1..8 on inset / secondary markers
    ns = np.arange(1, 9)
    psums = [sum(1.0 / (u_ir + b0 * (nn - k)) ** 2 for k in range(nn)) for nn in ns]
    ax1.plot(ns, psums, "^:", color="#1e8449", lw=1.7, ms=5.0,
             label=r"Partial sum $\sum_{k=0}^{n-1} g_k(n)^4$ (bounded by $\frac{1}{2}$)")
    ax1.axhline(0.5, color="#1e8449", ls="-.", lw=1.1, alpha=0.75,
                label=r"Uniform telescoping cap $(b_0 u_{\mathrm{IR}})^{-1} = 1/2$")

    ax1.set_xlabel(r"Scale index $k$ (or tower depth $n$)")
    ax1.set_ylabel("Coupling / cumulative remainder weight")
    ax1.set_title("(a) Asymptotically Free Flow & Uniform Summability")
    ax1.set_xlim(-0.3, 8.3)
    ax1.set_ylim(0.0, 0.58)
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92)

    # Panel B: Parameter plane (log2 N, beta) — v1 collapse vs v2 injective family escaping strong coupling
    beta_ir, gamma = 1.0, 0.5
    beta_sc = 2.2
    ax2.axhspan(0.0, beta_sc, color="#f9ebea", alpha=0.85, label=r"Strong-coupling ball $\beta \leq \beta_{\mathrm{sc}}$")
    ax2.axhline(beta_sc, color="#c0392b", ls="--", lw=1.2)

    # v1 collapsed fixed-beta points (all map onto n=1 slice at fixed beta = 1.5)
    v1_logN = [3, 4, 5, 6]
    ax2.scatter(v1_logN, [1.5] * len(v1_logN), s=55, marker="x", color="#922b21", lw=2.0,
                label=r"v1 fixed-$\beta$ tower (collapses to $n=1$ slice)", zorder=5)

    # v2 injective trajectories for M0 = 4, 6, 8 across depths n = 1..5
    colors = ["#1b4f72", "#2e86c1", "#148f77"]
    markers = ["o", "s", "D"]
    for idx, m0 in enumerate([4, 6, 8]):
        ns_v2 = np.arange(1, 6)
        logN = ns_v2 + np.log2(m0)
        betas = beta_ir + gamma * ns_v2
        ax2.plot(logN, betas, marker=markers[idx], color=colors[idx], lw=1.7, ms=5.0,
                 label=rf"v2 injective trajectory ($M_0 = {m0}$, $n=1\ldots 5$)")

    ax2.set_xlabel(r"Fine torus scale $\log_2(N) = n + \log_2 M_0$")
    ax2.set_ylabel(r"Bare coupling $\beta_0(n) = \beta_{\mathrm{IR}} + \gamma n$")
    ax2.set_title("(b) Domain Injectivity & Strong-Coupling Exit")
    ax2.set_xlim(2.6, 8.5)
    ax2.set_ylim(0.5, 4.0)
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig1_af_flow_and_noncollapse.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)


def make_fig2() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.1))

    # Panel A: Generalized r-staple terminal separation D_n^(r)(n, u) at n = 3 vs IR offset u
    n = 3
    us = np.arange(1, 7)
    styles = [(0, "#1b4f72", "o-", r"$r=0$ (bare, threshold $u \geq 1$)"),
              (1, "#1e8449", "s-", r"$r=1$ (1-staple, threshold $u \geq 2$)"),
              (2, "#b9770e", "^-", r"$r=2$ (2-staple, threshold $u \geq 3$)")]
    ax1.axhspan(-30, 0, color="#fdedec", alpha=0.8, label=r"Support overlap region ($D \leq 0$)")
    ax1.axhline(0, color="#7b241c", ls="--", lw=1.1)
    for r, col, st, lbl in styles:
        seps = (2 ** n) * (2 * us) - ((2 * r + 1) * (2 ** n) - 2 * r + 1)
        ax1.plot(us, seps, st, color=col, lw=1.8, ms=5.2, label=lbl)

    ax1.set_xlabel(r"Physical IR separation index $u$ (at depth $n = 3$)")
    ax1.set_ylabel(r"Terminal touch-walk separation $D_n^{(r)}(3, u)$")
    ax1.set_title(r"(a) Generalized $r$-Staple Phase Threshold ($u \geq r + 1$)")
    ax1.set_xticks(us)
    ax1.set_ylim(-28, 92)
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)

    # Panel B: Concrete Z2 gauge ladder Witness W1 (T = [[5,2],[2,2]], N=16, L=8): unrenormalized amplification
    # Exact rational ratios c_k / c_0
    c0 = 6065132175452086272 / 7958661109952043104206849
    c1 = 9097731489583706112 / 7958661109952043104206849
    c2 = 111454344324329352192 / 7958661109952043104206849
    ratios_unren = [1.0, c1 / c0, c2 / c0]
    # Wave-function-renormalized Witness W3 ratios c_k^(2)(1) / c_0^(2)(1) at n=2
    # c0 = 169/288, c1 = 10/18 = 160/288, c2 = 1/2 = 144/288
    ratios_w3 = [1.0, (160.0 / 288.0) / (169.0 / 288.0), (144.0 / 288.0) / (169.0 / 288.0)]

    ks = np.array([0, 1, 2])
    width = 0.34
    bars1 = ax2.bar(ks - width / 2, ratios_unren, width=width, color="#b03a2e", alpha=0.88,
                    label=r"Witness W1: bare $\mathbb{Z}_2$ ladder $c_k / c_0$ ($Z_k \equiv 1$)")
    bars2 = ax2.bar(ks + width / 2, ratios_w3, width=width, color="#1b4f72", alpha=0.88,
                    label=r"Witness W3: AF tower $c_k^{(2)} / c_0^{(2)}$ (controlled UV)")

    for bar, val in zip(bars1, ratios_unren):
        ax2.text(bar.get_x() + bar.get_width() / 2, val + 0.45, f"{val:.2f}x",
                 ha="center", va="bottom", fontsize=8.0, color="#7b241c", fontweight="bold")
    for bar, val in zip(bars2, ratios_w3):
        ax2.text(bar.get_x() + bar.get_width() / 2, val + 0.45, f"{val:.2f}x",
                 ha="center", va="bottom", fontsize=8.0, color="#154360")

    ax2.set_xticks(ks)
    ax2.set_xticklabels([r"$k=0$ (UV)", r"$k=1$", r"$k=2$ (IR)"])
    ax2.set_ylabel(r"Normalized correlator ratio $c_k / c_0$")
    ax2.set_title(r"(b) Bare Ladder Amplification vs. Controlled AF Tower")
    ax2.set_ylim(0, 21.5)
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)

    fig.tight_layout()
    fig.savefig(FIG_DIR / "fig2_rstaple_support_and_ladder.pdf", format="pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated figures/fig1_af_flow_and_noncollapse.pdf and figures/fig2_rstaple_support_and_ladder.pdf.")
