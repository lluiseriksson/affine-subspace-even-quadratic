#!/usr/bin/env python3
"""
make_figures.py — Publication-Grade Computer Modern Figure Generator
Paper: "Quadratic-Order Sharp Bounds for Even-Weight Affine Subspace Statistics
        in F_2^n via a Multi-Scale Bonferroni-Fourier Hierarchy"
Author: Lluis Eriksson (2026) | AIRR ID: ARR-2026-6EXR6BCV149TARQD

Generates `fig_even_quadratic.pdf` and `fig_even_quadratic.png` (300 DPI) using
matplotlib with Computer Modern (`cm`) mathtext styling.
"""

import json
import os
from fractions import Fraction
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Computer Modern Roman", "CMU Serif", "DejaVu Serif"],
    "mathtext.fontset": "cm",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.linewidth": 0.8,
})


def c_inf(k, terms=60):
    p = Fraction(1)
    for i in range(k + 1, k + terms + 1):
        p *= Fraction((1 << i) - 1, 1 << i)
    return float(p)


def xu_inf(k, terms=80):
    val = Fraction(1)
    for t in range(terms, -1, -1):
        ct = Fraction(1, 2) - Fraction(1, 1 << (k + t + 1))
        val = Fraction(1, 2) + ct * val
    return float(val)


def cxz_inf(k):
    if k < 2:
        return None
    best = Fraction(1)
    for a in range(2, k + 1):
        prod = Fraction(1)
        for i in range(1, a):
            prod *= Fraction((1 << k) - (1 << i), 1 << k)
        rho = Fraction(1, 1 << k) * Fraction((1 << a) - 1, 1 << a) * prod
        if 1 - rho < best:
            best = 1 - rho
    return float(best)


def thm1_inf(k):
    alpha = Fraction(1, 1 << k)
    beta = Fraction(3, 4) * alpha * alpha
    m = (1 << k) - 3
    return float(1 - (1 - Fraction(1, 1 << m)) * alpha + beta)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "certs_export.json"), "r", encoding="utf-8") as f:
        certs = json.load(f)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.2, 4.45))

    # --- Panel (a): Log-scale gap U(k) - c(oo, k) across k = 1..8 ---
    ks = list(range(1, 9))
    lbs = [c_inf(k) for k in ks]
    gaps_xu = [xu_inf(k) - lbs[i] for i, k in enumerate(ks)]

    ks_cxz = list(range(2, 9))
    gaps_cxz = [cxz_inf(k) - c_inf(k) for k in ks_cxz]

    # Our best upper bound: Theorem 2 (d >= 20) for k=1..3, Theorem 1 closed-form for k=4..8
    our_ubs = []
    for k in ks:
        if k <= 3:
            num, den = certs[f"k{k}_d20"]["ub"]
            our_ubs.append(num / den)
        else:
            our_ubs.append(thm1_inf(k))
    gaps_our = [our_ubs[i] - lbs[i] for i, k in enumerate(ks)]

    ax1.semilogy(ks, gaps_xu, "o--", color="#666666", lw=1.6, ms=5.5, label=r"Xu (2026) Eq. (1): $\Theta(2^{-k})$")
    ax1.semilogy(ks_cxz, gaps_cxz, "s-.", color="#C0392B", lw=1.6, ms=5.5, label="Chao\u2013Xu\u2013Zakharov (2026): " + r"$O(2^{-3k/2})$")
    ax1.semilogy(ks, gaps_our, "D-", color="#1B4F72", lw=2.1, ms=5.8, label="This work (Thms. 1\u20132): " + r"$\leq (\frac{5}{12}+o(1))2^{-2k}$")

    # Asymptotic reference slope (5/12)*2^{-2k}
    k_ref = np.linspace(1.5, 8.2, 100)
    ax1.semilogy(k_ref, (5.0 / 12.0) * (2.0 ** (-2.0 * k_ref)), ":", color="#2E86C1", lw=1.2,
                 label=r"Exact asymptote $\frac{5}{12}\,2^{-2k}$")

    # Clean annotations
    ax1.annotate(r"$12.3\times$ tighter", xy=(4, gaps_our[3]), xytext=(2.25, 4.2e-4),
                 fontsize=8.3, color="#1B4F72",
                 arrowprops=dict(arrowstyle="->", color="#1B4F72", lw=0.9))
    ax1.annotate(r"$68.6\times$ tighter", xy=(8, gaps_our[7]), xytext=(5.55, 1.3e-5),
                 fontsize=8.3, color="#1B4F72",
                 arrowprops=dict(arrowstyle="->", color="#1B4F72", lw=0.9))
    ax1.annotate(r"CXZ vacuous at $k=1$", xy=(2, gaps_cxz[0]), xytext=(1.12, 0.23),
                 fontsize=8.0, color="#C0392B",
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=0.85))

    ax1.set_xlabel(r"2-adic valuation $k = \nu_2(s)$")
    ax1.set_ylabel(r"Gap to parallel-flat lower bound $U(k) - c(\infty, k)$")
    ax1.set_title(r"(a) Second-Order Gap Scaling ($d \to \infty$)")
    ax1.set_xticks(ks)
    ax1.set_xlim(0.75, 8.35)
    ax1.set_ylim(3e-6, 0.45)
    ax1.grid(True, which="major", ls=":", alpha=0.45)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")

    # --- Panel (b): Small-k Uniform Windows (k = 1, 2, 3, d -> oo) ---
    cats = [r"$k=1$" + "\n" + r"($s\equiv 2\ (\mathrm{mod}\ 4)$)",
            r"$k=2$" + "\n" + r"($s\equiv 4\ (\mathrm{mod}\ 8)$)",
            r"$k=3$" + "\n" + r"($s\equiv 8\ (\mathrm{mod}\ 16)$)"]
    x = np.arange(len(cats))
    w = 0.19

    lb_vals = [c_inf(1), c_inf(2), c_inf(3)]
    our_vals = [certs["k1_d20"]["ub"][0] / certs["k1_d20"]["ub"][1],
                certs["k2_d20"]["ub"][0] / certs["k2_d20"]["ub"][1],
                certs["k3_d20"]["ub"][0] / certs["k3_d20"]["ub"][1]]
    xu_vals = [xu_inf(1), xu_inf(2), xu_inf(3)]
    cxz_vals = [np.nan, cxz_inf(2), cxz_inf(3)]

    ax2.bar(x - 1.5 * w, lb_vals, width=w, color="#2E8B57", alpha=0.88, label=r"Lower bound $c(\infty, k)$")
    ax2.bar(x - 0.5 * w, our_vals, width=w, color="#1B4F72", alpha=0.92, label=r"This work (Thm. 2, $d\geq 20$)")
    ax2.bar(x + 0.5 * w, xu_vals, width=w, color="#888888", alpha=0.85, label=r"Xu (2026) Eq. (1)")
    ax2.bar(x[1:] + 1.5 * w, cxz_vals[1:], width=w, color="#C0392B", alpha=0.85, label="Chao\u2013Xu\u2013Zakharov (2026)")

    # Reference line at 4/5 = 0.80 for k = 2 barrier — placed cleanly in left open space over k = 1
    ax2.axhline(0.80, color="#1B4F72", ls="--", lw=1.0, alpha=0.65)
    ax2.text(-0.42, 0.808, r"$4/5 = 0.80$ barrier" + "\n" + r"(broken at $k=2$, $d\geq 9$)",
             fontsize=7.7, color="#1B4F72", va="bottom", ha="left")

    # Directed-rounded value labels above bars
    lb_labels = [r"$0.5775$", r"$0.7701$", r"$0.8801$"]
    our_labels = [r"$0.6841$", r"$0.7984$", r"$0.8869$"]
    xu_labels = [r"$0.7113$", r"$0.8449$", r"$0.9196$"]
    cxz_labels = ["", r"$0.9063$", r"$0.9297$"]
    for i in range(3):
        ax2.text(x[i] - 1.5 * w, lb_vals[i] + 0.006, lb_labels[i], ha="center", va="bottom", fontsize=7.2, color="#1E6B40")
        if i == 1:
            # Place k=2 value cleanly inside top of bar in crisp white bold so it never touches the y=0.80 line
            ax2.text(x[i] - 0.5 * w, our_vals[i] - 0.012, our_labels[i], ha="center", va="top", fontsize=7.0, fontweight="bold", color="white")
        else:
            ax2.text(x[i] - 0.5 * w, our_vals[i] + 0.006, our_labels[i], ha="center", va="bottom", fontsize=7.2, fontweight="bold", color="#1B4F72")
        ax2.text(x[i] + 0.5 * w, xu_vals[i] + 0.006, xu_labels[i], ha="center", va="bottom", fontsize=7.2, color="#444444")
        if i >= 1:
            ax2.text(x[i] + 1.5 * w, cxz_vals[i] + 0.006, cxz_labels[i], ha="center", va="bottom", fontsize=7.2, color="#A93226")
    ax2.text(x[0] + 1.5 * w, 0.525, "vacuous", ha="center", va="bottom", fontsize=7.2, rotation=90, color="#C0392B")

    ax2.set_ylabel(r"Asymptotic affine statistic $\lambda^*(d, j\cdot 2^k)$")
    ax2.set_title(r"(b) Small-$k$ Bounds ($k = 1, 2, 3$)")
    ax2.set_xticks(x)
    ax2.set_xticklabels(cats)
    ax2.set_ylim(0.50, 0.99)
    ax2.grid(True, axis="y", ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.94, edgecolor="#CCCCCC")

    plt.tight_layout(pad=1.3)
    out_pdf = os.path.join(here, "fig_even_quadratic.pdf")
    out_png = os.path.join(here, "fig_even_quadratic.png")
    fig.savefig(out_pdf, bbox_inches="tight")
    fig.savefig(out_png, dpi=300, bbox_inches="tight")
    print(f"Saved {out_pdf} and {out_png}")


if __name__ == "__main__":
    main()
