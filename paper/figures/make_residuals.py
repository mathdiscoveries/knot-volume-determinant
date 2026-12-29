#!/usr/bin/env python3
"""Generate the residual crossing-number distribution figure (300 DPI) for
`knot-volume-determinant` Draft 3.

The per-c counts are the recorded sweep tallies; the script asserts that
they sum to the totals in Section 4, Table 2. The figure is
placed at column width (3.40 in), so font sizes are print sizes (none under
8 pt).
"""
from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import numpy as np  # noqa: E402

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
GOLD_TEXT = '#8A6108'
TINT = '#C8D9E6'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
INK = '#1A1A1A'
WIDTH, HEIGHT = 3.40, 1.64
PT = 8.2

C7 = np.arange(20, 26)
ROWS7 = np.array([2, 144, 180, 158, 42, 132])
KNOTS7 = np.array([0, 80, 80, 52, 16, 72])
C8 = np.arange(20, 39)
ROWS8 = np.array([
    232, 1578, 4349, 8539, 12505, 18233, 19456, 24794, 38760,
    47157, 52397, 62336, 59422, 30704, 16608, 8144, 7152, 5408, 24,
])
KNOTS8 = np.array([
    100, 488, 1534, 2884, 4702, 5184, 6360, 8758, 15862,
    18050, 23132, 24188, 29078, 14480, 8556, 4144, 3392, 2736, 0,
])


def check_tallies():
    assert (ROWS7.sum(), KNOTS7.sum()) == (658, 300)
    assert (ROWS8.sum(), KNOTS8.sum()) == (417798, 173628)


def style(ax, ylabel, title):
    ax.grid(axis='y', color=PANEL, lw=0.7, zorder=0)
    ax.tick_params(labelsize=PT, colors=INK, length=2.0, pad=1.5)
    ax.set_xlabel('crossing number c', fontsize=PT, color=INK, labelpad=1)
    if ylabel:
        ax.set_ylabel(ylabel, fontsize=PT, color=INK, labelpad=1)
    ax.spines['top'].set_visible(False)
    ax.spines['right'].set_visible(False)
    ax.set_title(title, loc='left', fontsize=PT, fontweight='bold',
                 color=DARK_NAVY, pad=3.5)


def bars(ax, c, rows, knots, scale=1.0, width=0.66):
    knot_bar = ax.bar(c, knots / scale, width=width, color=NAVY, zorder=3,
                      label='knots (certified)')
    link_bar = ax.bar(c, (rows - knots) / scale, width=width,
                      bottom=knots / scale, color=TINT, edgecolor=RULE,
                      lw=0.5, zorder=3, label='multicomponent links (excluded)')
    return knot_bar, link_bar


def panel_t7(ax):
    handles = bars(ax, C7, ROWS7, KNOTS7)
    ax.set_xlim(19.4, 25.6)
    ax.set_ylim(0, 222)
    ax.set_xticks([20, 22, 24])
    ax.set_yticks([0, 100, 200])
    style(ax, 'rows', 'A. t = 7 (E7.21)')
    return handles


def panel_t8(ax):
    bars(ax, C8, ROWS8, KNOTS8, scale=1000.0, width=0.74)
    ax.set_xlim(19.3, 38.7)
    ax.set_ylim(0, 66)
    ax.set_xticks([20, 26, 32, 38])
    ax.set_yticks([0, 30, 60])
    ax.set_yticklabels(['0', '30k', '60k'])
    style(ax, '', 'B. t = 8 (37 map classes)')


def main() -> int:
    parser = argparse.ArgumentParser(
        description='Build the residual crossing-number figure.')
    parser.add_argument('-o', '--outfile',
                        default='figures/residual_distributions.png',
                        help='Output PNG path')
    args = parser.parse_args()
    check_tallies()

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Arial', 'Helvetica'],
        'axes.edgecolor': RULE,
        'axes.linewidth': 0.7,
    })
    fig, (ax0, ax1) = plt.subplots(
        1, 2, figsize=(WIDTH, HEIGHT), dpi=300, facecolor='white',
        gridspec_kw={'width_ratios': [1.0, 1.75], 'wspace': 0.30,
                     'left': 0.135, 'right': 0.985, 'top': 0.718,
                     'bottom': 0.244},
    )
    handles = panel_t7(ax0)
    panel_t8(ax1)
    fig.legend(handles=handles, loc='upper center', ncol=2, frameon=False,
               fontsize=PT, bbox_to_anchor=(0.50, 1.0), handlelength=1.1,
               handletextpad=0.4, columnspacing=1.2, borderaxespad=0.1)

    out_path = Path(args.outfile)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = out_path.with_suffix('.out')
    receipt.write_text(
        f'{out_path.name}: {WIDTH:.2f}in x {HEIGHT:.2f}in @ 300 DPI '
        f'({round(WIDTH * 300)}x{round(HEIGHT * 300)} px), Draft 3, '
        f'fonts {PT} pt at print size\n'
        'Panel A: t=7 c=20..25, 300 knots (0,80,80,52,16,72) + 358 links '
        '= 658 rows\n'
        'Panel B: t=8 c=20..38, 173628 knots + 244170 links = 417798 rows '
        '(row peak 62336 at c=31; knot peak 29078 at c=32)\n'
        'Tally sums asserted against Propositions 6 and 8\n',
        encoding='utf-8',
    )
    print(f'Wrote {out_path} and {receipt}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
