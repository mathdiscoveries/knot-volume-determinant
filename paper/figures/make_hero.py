#!/usr/bin/env python3
"""Generate the page-one graphic (6.50 x 1.84 in canvas, 300 DPI) for
`knot-volume-determinant`.

Labels are 8.4 pt or more on the canvas. The illustrated PDF prints it smaller.
"""
from __future__ import annotations

import argparse
from decimal import Decimal
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
GREEN = "#1E6B45"
TINT = "#EDF3F7"
CHECK = "#C8D9E6"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"
PT = 8.4
TITLE_PT = 8.6


def main() -> int:
    parser = argparse.ArgumentParser(description="Build Page-1 hero figure.")
    parser.add_argument(
        "-o", "--outfile",
        default="figures/hero_knot_volume_determinant.png",
        help="Output PNG path",
    )
    args = parser.parse_args()

    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Arial", "Helvetica"],
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.7,
    })

    # 6.50 in x 1.84 in (AR = 3.53:1), labels >= 8.4 pt
    fig = plt.figure(figsize=(6.50, 1.84), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 3,
        width_ratios=[1.32, 1.02, 1.12],
        wspace=0.40,
        left=0.060, right=0.988, top=0.87, bottom=0.215,
    )

    # --- Panel A: Crossing-number gap closed for t = 7 and t = 8 ---
    ax0 = fig.add_subplot(gs[0, 0])
    ax0.set_xscale("log")
    ax0.set_xlim(5, 400000)
    ax0.set_ylim(-0.72, 2.12)

    ys = [1.28, 0.20]
    labels_y = ["t = 7", "t = 8"]
    burton_thr = [16178, 81399]
    check_thr = [3987, 16788]
    strip = 0.32
    edge = 400000

    for num, y, bthr, cthr in zip((1, 2), ys, burton_thr, check_thr):
        # Top strip, prior work: CKP (2016) checked c <= 16 and Burton (2018,
        # Thm. 5.1) covers c >= 16,178 (t = 7) and c >= 81,399 (t = 8).
        # Middle strip, this work: Theorem 1 (t = 7) and Theorem 2 (t = 8)
        # cover every c >= 17.
        # Bottom strip, this work outside Lean: our exact check of an
        # Ito-type estimate at t = 7, 8, with the Lackenby-Agol-Thurston
        # volume bound, covers c >= 3,987 and c >= 16,788.
        top, low = y + strip, y - strip
        ax0.barh(top, 17 - 5, left=5, height=strip, color=RULE, edgecolor="none", zorder=2)
        ax0.barh(top, edge - bthr, left=bthr, height=strip, color=GOLD, edgecolor="none", zorder=3)
        ax0.barh(y, edge - 17, left=17, height=strip, color=NAVY, edgecolor="none", zorder=3)
        ax0.barh(low, edge - cthr, left=cthr, height=strip, facecolor=CHECK, edgecolor=NAVY, lw=0.5, hatch="////", zorder=3)
        ax0.text(bthr * 0.80, top - 0.015, f"≥{bthr:,}", ha="right", va="center", fontsize=PT, color="#7D5A08", fontweight="bold", zorder=5)
        ax0.text(2600, y - 0.015, f"Theorem {num}", ha="center", va="center", fontsize=PT, color="white", fontweight="bold", zorder=5)
        ax0.text(cthr * 0.80, low - 0.015, f"≥{cthr:,}", ha="right", va="center", fontsize=PT, color=NAVY, fontweight="bold", zorder=5)

    # Left-anchored just right of the y-axis spine so the spine never cuts it
    ax0.text(5.6, 1.79, "CKP ≤16", ha="left", va="bottom", fontsize=PT, color=MUTED, fontweight="bold")
    ax0.text(edge, 1.79, "Burton 2018", ha="right", va="bottom", fontsize=PT, color="#8A6108", fontweight="bold")
    ax0.barh(-0.52, 6.5, left=6, height=0.20, facecolor=CHECK, edgecolor=NAVY, lw=0.5, hatch="////", zorder=3)
    ax0.text(17, -0.535, "our check, not in Lean", ha="left", va="center", fontsize=PT, color=NAVY, fontweight="bold")

    ax0.set_yticks(ys)
    ax0.set_yticklabels(labels_y, fontsize=PT, fontweight="bold", color=INK)
    ax0.set_xticks([10, 100, 1000, 10000, 100000])
    ax0.set_xticklabels(["10", "$10^2$", "$10^3$", "$10^4$", "$10^5$"], fontsize=PT, color=INK)
    ax0.tick_params(axis="x", length=2.5, pad=2)
    ax0.tick_params(axis="y", length=0, pad=3)
    ax0.set_xlabel("crossing number c (log)", fontsize=PT, color=INK, labelpad=2)
    ax0.spines["top"].set_visible(False)
    ax0.spines["right"].set_visible(False)
    ax0.set_title("A. Gap Closed (c ≥ 17)", loc="left", fontsize=TITLE_PT, fontweight="bold", color=DARK_NAVY, pad=4)

    # --- Panel B: Two-stage elimination funnel (log scale) ---
    ax1 = fig.add_subplot(gs[0, 1])
    stages = ["Cells", "Exp.", "Knot rows"]
    x = np.arange(len(stages))
    w = 0.34
    t7_vals = [351593, 72, 300]
    t8_vals = [4867828, 7092, 173628]

    ax1.bar(x - w / 2, t7_vals, width=w, color=NAVY, label="t=7", zorder=3)
    ax1.bar(x + w / 2, t8_vals, width=w, color=GOLD, label="t=8", zorder=3)
    ax1.set_yscale("log")
    ax1.set_ylim(10, 1.2e8)
    ax1.set_yticks([1e2, 1e4, 1e6])
    ax1.set_yticklabels(["$10^2$", "$10^4$", "$10^6$"], fontsize=PT, color=INK)
    ax1.set_xticks(x)
    ax1.set_xticklabels(stages, fontsize=PT, color=INK)
    ax1.tick_params(length=2.5, pad=2)
    ax1.grid(axis="y", color=PANEL, lw=0.7, zorder=0)

    t7_lbl = ["352k", "72", "300"]
    t8_lbl = ["4.87M", "7.1k", "174k"]
    for xi, v7, l7, v8, l8 in zip(x, t7_vals, t7_lbl, t8_vals, t8_lbl):
        if xi == 0:
            # Tall "Cells" bars: labels sit inside, rotated, clear of the axis
            ax1.text(xi - w / 2, 22, l7, ha="center", va="bottom", rotation=90, fontsize=PT, color="white", fontweight="bold", zorder=4)
            ax1.text(xi + w / 2, 22, l8, ha="center", va="bottom", rotation=90, fontsize=PT, color=INK, fontweight="bold", zorder=4)
            continue
        # t=7 labels end left of the bar junction, clear of the tall t=8 bar
        ax1.text(xi - 0.06, v7 * 1.30, l7, ha="right", va="bottom", fontsize=PT, color=DARK_NAVY, fontweight="bold")
        ax1.text(xi + w / 2, v8 * 1.30, l8, ha="center", va="bottom", fontsize=PT, color="#8A6108", fontweight="bold")

    # Legend cleanly in the open top-right area above Exp./Knots
    ax1.legend(
        fontsize=PT, frameon=False, loc="upper right",
        bbox_to_anchor=(1.03, 1.04), ncol=2,
        handlelength=0.8, columnspacing=0.6, handletextpad=0.3, borderpad=0.1,
    )
    ax1.set_xlabel("elimination stage", fontsize=PT, color=INK, labelpad=2)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.set_title("B. Bounds → Knot rows", loc="left", fontsize=TITLE_PT, fontweight="bold", color=DARK_NAVY, pad=4)

    # --- Panel C: Tightest certified margins vs 2 pi log tau ---
    ax2 = fig.add_subplot(gs[0, 2])
    cases = ["E7.21", "E8.143", "E8.76"]
    y2 = np.arange(len(cases))[::-1]
    vol_hi_dec = [
        Decimal("28.032823"),
        Decimal("35.70710403562563"),
        Decimal("34.06806413898797"),
    ]
    rhs_bd_dec = [
        Decimal("47.2510"),
        Decimal("55.5361"),
        Decimal("56.7695"),
    ]
    vol_hi = [float(v) for v in vol_hi_dec]
    rhs_bd = [float(v) for v in rhs_bd_dec]
    ratios = ["0.593", "0.643", "0.600"]

    ax2.barh(y2, rhs_bd, height=0.50, color=TINT, edgecolor=RULE, lw=0.7, label="2π log τ", zorder=2)
    ax2.barh(y2, vol_hi, height=0.50, color=GREEN, edgecolor="none", label="cert vol", zorder=3)

    for yi, vh, rb, rt in zip(y2, vol_hi, rhs_bd, ratios):
        ax2.text(vh - 1.2, yi, f"≈{vh:.1f}", ha="right", va="center", fontsize=PT, color="white", fontweight="bold", zorder=4)
        ax2.text(rb + 1.4, yi, rt, ha="left", va="center", fontsize=PT, color=DARK_NAVY, fontweight="bold", zorder=4)

    ax2.set_xlim(0, 76)
    ax2.set_ylim(-0.55, 3.05)
    ax2.set_yticks(y2)
    ax2.set_yticklabels(cases, fontsize=PT, fontweight="bold", color=INK)
    ax2.set_xticks([0, 20, 40, 60])
    ax2.tick_params(axis="x", labelsize=PT, colors=INK, length=2.5, pad=2)
    ax2.tick_params(axis="y", length=0, pad=3)
    ax2.set_xlabel("volume vs. 2π log τ", fontsize=PT, color=INK, labelpad=2)
    ax2.legend(
        fontsize=PT, frameon=False, loc="upper left",
        bbox_to_anchor=(-0.02, 1.05), ncol=2,
        handlelength=0.85, columnspacing=0.65, handletextpad=0.3, borderpad=0.1,
    )
    ax2.spines["top"].set_visible(False)
    ax2.spines["right"].set_visible(False)
    ax2.set_title("C. Certified Margin", loc="left", fontsize=TITLE_PT, fontweight="bold", color=DARK_NAVY, pad=4)

    out_path = Path(args.outfile)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, facecolor="white")
    plt.close(fig)

    receipt = out_path.with_suffix(".out")
    receipt.write_text(
        "hero_knot_volume_determinant.png: 6.50in x 1.84in @ 300 DPI (1950x552 px)\n"
        "Panel A: prior work c <= 16 (CKP 2016) and Burton 2018, Thm. 5.1: c >= 16178 (t=7), c >= 81399 (t=8); this work (Theorems 1-2): c >= 17; this work, outside Lean (checked Ito-type estimate with Lackenby-Agol-Thurston): c >= 3987 (t=7), c >= 16788 (t=8)\n"
        "Panel B: t=7 (351593 -> 72 -> 300), t=8 (4867828 -> 7092 -> 173628)\n"
        "Labels >= 8.4 pt\n"
        "Panel C: tightest ratios (E7.21, E8.143, E8.76) ≈28.0/47.251=0.593, ≈35.7/55.536=0.643, ≈34.1/56.770=0.600\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_path} and {receipt}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
