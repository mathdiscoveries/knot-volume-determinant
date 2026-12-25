#!/usr/bin/env python3
"""Generate Page-1 wide-banner hero figure (1:1 print scale, 300 DPI) for
`knot-volume-determinant` Draft 4.

The hero prints at about 0.97 scale, so labels are set at 8.4 pt or more.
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

    # 6.50 in x 1.60 in (AR = 4.06:1), labels >= 8.4 pt
    fig = plt.figure(figsize=(6.50, 1.60), dpi=300, facecolor="white")
    gs = fig.add_gridspec(
        1, 3,
        width_ratios=[1.22, 1.05, 1.18],
        wspace=0.40,
        left=0.060, right=0.988, top=0.80, bottom=0.25,
    )

    # --- Panel A: Crossing-number gap closed for t = 7 and t = 8 ---
    ax0 = fig.add_subplot(gs[0, 0])
    ax0.set_xscale("log")
    ax0.set_xlim(5, 400000)
    ax0.set_ylim(-0.52, 1.82)

    ys = [1.05, 0.12]
    labels_y = ["t = 7", "t = 8"]
    ito_thr = [3987, 16788]
    burton_thr = [16178, 81399]

    for y, ithr, bthr in zip(ys, ito_thr, burton_thr):
        # Prior range: CKP 2016 checked c <= 16; Ito (2023) + LAT gives
        # 3,987 / 16,788 (lowering Burton's 16,178 / 81,399).
        ax0.barh(y, 17 - 5, left=5, height=0.36, color=RULE, edgecolor="none", zorder=2)
        ax0.barh(y, ithr - 17, left=17, height=0.36, color=NAVY, edgecolor="none", zorder=3)
        ax0.barh(y, 400000 - ithr, left=ithr, height=0.36, color=GOLD, edgecolor="none", zorder=2)
        ax0.plot([17, 17], [y - 0.23, y + 0.23], color=DARK_NAVY, lw=1.0, zorder=4)
        ax0.plot([bthr, bthr], [y - 0.18, y + 0.18], color="#7D5A08", lw=0.9, ls="--", zorder=4)

    # Left-anchored just right of the y-axis spine so the spine never cuts it
    ax0.text(6.0, 1.46, "≤16", ha="left", va="bottom", fontsize=PT, color=MUTED, fontweight="bold")
    ax0.text(560, 1.46, "This work", ha="center", va="bottom", fontsize=PT, color=NAVY, fontweight="bold")
    ax0.text(72000, 1.46, "Ito+LAT", ha="center", va="bottom", fontsize=PT, color="#9A6E0B", fontweight="bold")

    ax0.text(3987 * 0.72, 1.05, "3,987", ha="right", va="center", fontsize=PT, color="white", fontweight="bold", zorder=5)
    ax0.text(16788 * 0.72, 0.12, "16,788", ha="right", va="center", fontsize=PT, color="white", fontweight="bold", zorder=5)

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
        "hero_knot_volume_determinant.png: 6.50in x 1.60in @ 300 DPI (1950x480 px)\n"
        "Panel A: t=7 gap [17, 3987] (Burton 16178), t=8 gap [17, 16788] (Burton 81399); prior <=16 (CKP 2016)\n"
        "Panel B: t=7 (351593 -> 72 -> 300), t=8 (4867828 -> 7092 -> 173628)\n"
        "Draft 6 hero, labels >= 8.4 pt\n"
        "Panel C: tightest ratios (E7.21, E8.143, E8.76) ≈28.0/47.251=0.593, ≈35.7/55.536=0.643, ≈34.1/56.770=0.600\n",
        encoding="utf-8",
    )
    print(f"Wrote {out_path} and {receipt}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
