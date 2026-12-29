#!/usr/bin/env python3
"""Generate the proof-architecture schematic (300 DPI) for
`knot-volume-determinant` Draft 6.

Coordinates are in inches, so every font size below is its print size at
100% scale; nothing is set under 8 pt.
"""
from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.patches as mpatches  # noqa: E402
import matplotlib.pyplot as plt  # noqa: E402

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
AMBER = '#8A6108'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
MUTED = '#4A5568'
INK = '#1A1A1A'

WIDTH, HEIGHT = 6.90, 2.27
BOX_W, BOX_H = 3.27, 0.76
TITLE_PT, BODY_PT, TAG_PT = 8.6, 8.2, 8.0


def draw_box(ax, x, y, title, lines, tag, tag_bg, tag_fg, border, fill):
    ax.add_patch(mpatches.FancyBboxPatch(
        (x, y), BOX_W, BOX_H,
        boxstyle='round,pad=0.0,rounding_size=0.05',
        facecolor=fill, edgecolor=border, linewidth=1.0, zorder=2,
    ))
    ax.text(x + 0.08, y + BOX_H - 0.07, title, ha='left', va='top',
            fontsize=TITLE_PT, fontweight='bold', color=DARK_NAVY, zorder=3)
    tag_w = 0.074 * len(tag) + 0.16
    ax.add_patch(mpatches.Rectangle(
        (x + BOX_W - tag_w - 0.06, y + BOX_H - 0.25), tag_w, 0.19,
        facecolor=tag_bg, edgecolor='none', zorder=3,
    ))
    ax.text(x + BOX_W - tag_w / 2 - 0.06, y + BOX_H - 0.155, tag,
            ha='center', va='center', fontsize=TAG_PT, fontweight='bold',
            color=tag_fg, zorder=4)
    ax.text(x + 0.08, y + BOX_H - 0.31, '\n'.join(lines), ha='left',
            va='top', fontsize=BODY_PT, color=INK, linespacing=1.22,
            zorder=3)


def arrow(ax, start, end, color=NAVY, style='-'):
    ax.annotate('', xy=end, xytext=start, arrowprops=dict(
        arrowstyle='-|>', color=color, lw=1.2, ls=style))


def main() -> int:
    parser = argparse.ArgumentParser(
        description='Build the proof-architecture schematic.')
    parser.add_argument('-o', '--outfile',
                        default='figures/discovery_architecture.png',
                        help='Output PNG path')
    args = parser.parse_args()

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Arial', 'Helvetica'],
    })
    fig = plt.figure(figsize=(WIDTH, HEIGHT), dpi=300, facecolor='white')
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, WIDTH)
    ax.set_ylim(0, HEIGHT)
    ax.axis('off')

    left, right = 0.05, WIDTH - 0.05 - BOX_W
    top, low = HEIGHT - 0.05 - BOX_H, HEIGHT - 0.05 - 2 * BOX_H - 0.16
    draw_box(ax, left, top, '1. Plane-Map Enumeration', [
        '• Tutte R(7) = 408, R(8) = 1,938 proved in Lean 4',
        '• E = 7: 408 rootings, 18 classes (unconditional)',
        '• E = 8: 1,938 rootings, 62 classes (unconditional)',
    ], 'Lean 4', GREEN_BG, GREEN, GREEN, 'white')
    draw_box(ax, right, top, '2. Reduction Lemmas', [
        '• Nerve bound 2(6t − 2 − $D_{\\max}$)G  (Lem. 3, Lean*)',
        '• Bounds A & B, lowering  (Lem. 4–5, Lean)',
        '• Constants, 25 thresholds, Tutte  (Prop. 9, Lean)',
    ], 'Lean 4 + Lit.*', GREEN_BG, GREEN, GREEN, 'white')
    draw_box(ax, left, low, '3. Multiset & Terminal Reduction', [
        '• t = 7 sweep metadata: 1,103 sigs, 72,373 checks',
        '• t = 8: 7,092 multisets → 417,798 rows (Prop. 8)',
        '• Knot rows: 300 (t = 7), 173,628 (t = 8)',
    ], 'Lean 4', GREEN_BG, GREEN, GREEN, 'white')
    draw_box(ax, right, low, '4. SnapPy Volumes', [
        '• t = 7: 300 / 300 knot rows (max ratio 0.5933)',
        '• t = 8: 173,627 / 173,628 (max ratio 0.6430)',
        '• Last knot E8.76 (τ = 8,393): 14 route certs',
    ], 'Lean + Cert*', AMBER_BG, AMBER, GREEN, GREEN_BG)

    mid_top = top + BOX_H / 2
    mid_low = low + BOX_H / 2
    arrow(ax, (left + BOX_W + 0.02, mid_top), (right - 0.02, mid_top))
    arrow(ax, (left + BOX_W + 0.02, mid_low), (right - 0.02, mid_low))
    arrow(ax, (left + 0.8, top - 0.01), (left + 0.8, low + BOX_H + 0.01))
    arrow(ax, (right + 0.25, top - 0.01), (left + BOX_W - 0.05,
                                           low + BOX_H + 0.01),
          color=MUTED, style='--')

    foot_h = low - 0.10
    ax.add_patch(mpatches.Rectangle((0.05, 0.04), WIDTH - 0.10, foot_h,
                                    facecolor=PANEL, edgecolor='none',
                                    zorder=1))
    ax.text(0.13, 0.04 + foot_h * 0.81,
            'Theorems 1–2*   vol(K) < 2π log det(K) for alternating hyperbolic knots '
            'with $T_J$ ∈ {7, 8} and c ≥ 17.',
            ha='left', va='center', fontsize=BODY_PT, fontweight='bold',
            color=GREEN, zorder=3)
    ax.text(0.13, 0.04 + foot_h * 0.50,
            '*Assume Tait diagram realization, symmetry invariance, geometric bounds (§5) '
            'and row-matched SnapPy enclosures.',
            ha='left', va='center', fontsize=TAG_PT, color=MUTED,
            zorder=3)
    ax.text(0.13, 0.04 + foot_h * 0.19,
            'At t = 8 also assume that each certified upper endpoint is strictly below '
            '2π log τ (hsnappy_bound).',
            ha='left', va='center', fontsize=BODY_PT, color=MUTED,
            zorder=3)

    out_path = Path(args.outfile)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = out_path.with_suffix('.out')
    receipt.write_text(
        f'{out_path.name}: {WIDTH:.2f}in x {HEIGHT:.2f}in @ 300 DPI '
        f'({round(WIDTH * 300)}x{round(HEIGHT * 300)} px)\n'
        'Draft 6: four stages (unconditional Tutte R(7)/R(8) and plane-map '
        'census in Lean 4, reduction and kernel checks, unconditional t = 7 and '
        't = 8 first-stage + terminal placement reductions in Lean 4, SnapPy '
        'volumes) + scope footer; '
        f'fonts {TAG_PT}-{TITLE_PT} pt at print size\n',
        encoding='utf-8',
    )
    print(f'Wrote {out_path} and {receipt}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
