#!/usr/bin/env python3
"""Generate the worked-examples volume-bound comparison figure (300 DPI) for
`knot-volume-determinant` Draft 4.

Two stacked panels at column width (3.40 in):
  (a) Full scale (0..66) for 7-bond, 8-bond, E7.21, and E8.76.
  (b) Zoomed exceedance (bound - 2 pi log tau) for E7.21 and E8.76 so the
      small positive exceedances (+0.020 to +0.379) above 2 pi log tau are
      unmistakably visible right of zero.
"""
from __future__ import annotations

import argparse
from decimal import Decimal
import math
from pathlib import Path

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
GOLD_TEXT = '#7A5404'
RED = '#A62626'
RED_DARK = '#6E1616'
GREEN = '#1E6B45'
TINT = '#EDF3F7'
SAFE_TINT = '#EAF4EE'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
INK = '#1A1A1A'

V3 = Decimal('1.0149416064096536')
G_CAT = Decimal('0.9159655941772190')
V8 = Decimal('4') * G_CAT
WIDTH, HEIGHT = 3.40, 2.50
PT = 7.8


def bcb_cons(sizes: tuple[int, ...]) -> Decimal:
    weights = {
        1: V8,
        2: Decimal('6') * V3,
        3: Decimal('7.855'),
        4: Decimal('9.2376'),
    }
    cuts = {
        1: Decimal('15.4971'),
        2: Decimal('11') * V3,
        3: Decimal('10.087'),
        4: Decimal('10.2872'),
    }
    return (sum((weights.get(k, Decimal('10') * V3) for k in sizes),
                Decimal('0'))
            - cuts.get(max(sizes), Decimal('12.110')))


def init_rows():
    """Label, short label, BCB, nerve bound, 2 pi log tau, certified upper."""
    def row(label, short_label, sizes, six_t_minus_2, dmax, tau, cert):
        bcb = float(bcb_cons(sizes))
        nerve = float(Decimal(2 * (six_t_minus_2 - dmax)) * G_CAT)
        rhs = 2 * math.pi * math.log(tau)
        return (label, short_label, bcb, nerve, rhs, cert)
    return [
        row('7-bond\nτ = 1,024', '7-bond', (5, 2, 2, 2, 2, 2, 2), 40, 11,
            1024, None),
        row('8-bond\nτ = 1,472', '8-bond', (3, 2, 2, 2, 2, 2, 2, 2), 46, 12,
            1472, None),
        row('E7.21\nτ = 1,845', 'E7.21', (3, 3, 3, 4, 3, 3, 4), 40, 14,
            1845, Decimal('28.032823')),
        row('E8.76\nτ = 8,393', 'E8.76', (4, 6, 4, 6, 2, 2, 3, 7), 46, 15,
            8393, Decimal('34.06806413898797')),
    ]


def main() -> int:
    parser = argparse.ArgumentParser(
        description='Build the worked-examples bound comparison figure.')
    parser.add_argument('-o', '--outfile',
                        default='figures/bond_bounds_comparison.png',
                        help='Output PNG path')
    args = parser.parse_args()

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Arial', 'Helvetica'],
        'axes.edgecolor': RULE,
        'axes.linewidth': 0.7,
    })
    rows = init_rows()
    fig, (ax1, ax2) = plt.subplots(
        2, 1, figsize=(WIDTH, HEIGHT), dpi=300, facecolor='white',
        gridspec_kw={'height_ratios': [1.96, 1.42], 'hspace': 0.48},
    )
    fig.subplots_adjust(left=0.225, right=0.975, top=0.890, bottom=0.140)

    # Panel (a): Full volume/bound scale
    for idx, (_, _, bcb, nerve, rhs, cert) in enumerate(rows):
        yi = len(rows) - 1 - idx
        ax1.barh(yi, rhs, height=0.72, color=TINT, edgecolor=NAVY, lw=0.75,
                 zorder=1)
        ax1.text(1.2, yi, f'{rhs:.2f}', ha='left', va='center', fontsize=PT,
                 color=DARK_NAVY, fontweight='bold', zorder=6)
        ax1.plot(bcb, yi + 0.16, 's', ms=5.0, color=GOLD, mec=GOLD_TEXT,
                 mew=0.6, zorder=4)
        ax1.plot(nerve, yi - 0.16, '^', ms=5.4, color=RED, mec=RED_DARK,
                 mew=0.6, zorder=4)
        if cert is not None:
            ax1.plot(float(cert), yi, 'o', ms=5.6, color=GREEN, mec='#0F3D26',
                     mew=0.65, zorder=5)

    ax1.set_yticks(range(len(rows)))
    ax1.set_yticklabels([r[0] for r in rows][::-1], fontsize=PT - 0.2,
                        color=INK, linespacing=1.02)
    ax1.set_xlim(0, 66)
    ax1.set_ylim(-0.5, len(rows) - 0.5)
    ax1.set_xticks(range(0, 61, 20))
    ax1.tick_params(axis='x', labelsize=PT - 0.2, colors=INK, length=2.2,
                    pad=1.5)
    ax1.tick_params(axis='y', length=0, pad=3.5)
    ax1.grid(axis='x', color=PANEL, lw=0.7, zorder=0)
    ax1.set_xlabel('(a) volume or bound', fontsize=PT, color=INK, labelpad=1.5)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel (b): Zoomed residual exceedance (bound - 2 pi log tau) for E7.21 & E8.76
    zoom_rows = rows[2:]
    ax2.axvspan(-0.085, 0.0, color=SAFE_TINT, zorder=0)
    ax2.axvline(0.0, color=NAVY, ls='--', lw=0.95, zorder=2)

    for idx, (_, _, bcb, nerve, rhs, _) in enumerate(zoom_rows):
        yi = len(zoom_rows) - 1 - idx
        dbcb = bcb - rhs
        dnerve = nerve - rhs
        ax2.hlines(yi, 0.0, max(dbcb, dnerve), color='#C9D6DF', lw=1.0,
                   zorder=1)
        ax2.plot(dbcb, yi + 0.24, 's', ms=4.8, color=GOLD, mec=GOLD_TEXT,
                 mew=0.6, zorder=4)
        ax2.plot(dnerve, yi - 0.24, '^', ms=5.2, color=RED, mec=RED_DARK,
                 mew=0.6, zorder=4)
        if idx == 0:  # E7.21: dbcb=+0.2120, dnerve=+0.3792
            ax2.text(dbcb + 0.016, yi + 0.25, f'+{dbcb:.2f}', ha='left',
                     va='center', fontsize=PT - 0.6, color=GOLD_TEXT,
                     fontweight='bold', zorder=6)
            ax2.text(dnerve + 0.016, yi - 0.25, f'+{dnerve:.2f}', ha='left',
                     va='center', fontsize=PT - 0.6, color=RED_DARK,
                     fontweight='bold', zorder=6)
        else:  # E8.76: dnerve=+0.0204, dbcb=+0.0782
            ax2.text(dbcb + 0.016, yi + 0.25, f'+{dbcb:.3f}', ha='left',
                     va='center', fontsize=PT - 0.6, color=GOLD_TEXT,
                     fontweight='bold', zorder=6)
            ax2.text(dnerve + 0.016, yi - 0.27, f'+{dnerve:.3f}', ha='left',
                     va='center', fontsize=PT - 0.6, color=RED_DARK,
                     fontweight='bold', zorder=6)

    ax2.text(-0.042, 2.22, 'clears', ha='center', va='top', fontsize=PT - 1.1,
             color=GREEN, style='italic')
    ax2.text(0.015, 2.22, 'exceeds target (> 0)', ha='left', va='top',
             fontsize=PT - 1.1, color=RED_DARK, style='italic')

    ax2.set_yticks(range(len(zoom_rows)))
    ax2.set_yticklabels([r[1] for r in zoom_rows][::-1], fontsize=PT - 0.2,
                        color=INK)
    ax2.set_xlim(-0.085, 0.49)
    ax2.set_ylim(-0.68, 2.40)
    ax2.set_xticks([0.0, 0.1, 0.2, 0.3, 0.4])
    ax2.set_xticklabels(['0', '+0.1', '+0.2', '+0.3', '+0.4'])
    ax2.tick_params(axis='x', labelsize=PT - 0.2, colors=INK, length=2.2,
                    pad=1.5)
    ax2.tick_params(axis='y', length=0, pad=3.5)
    ax2.grid(axis='x', color=PANEL, lw=0.7, zorder=0)
    ax2.set_xlabel('(b) zoom: bound − 2π log τ (undecided rows)',
                   fontsize=PT, color=INK, labelpad=1.5)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    handles = [
        ax1.plot([], [], 's', ms=5.0, color=GOLD, mec=GOLD_TEXT,
                 label='BCB')[0],
        ax1.plot([], [], '^', ms=5.4, color=RED, mec=RED_DARK,
                 label='nerve')[0],
        ax1.plot([], [], 'o', ms=5.6, color=GREEN, mec='#0F3D26',
                 label='SnapPy vol')[0],
        ax1.barh(-10, 1, color=TINT, edgecolor=NAVY, lw=0.75,
                 label='2π log τ'),
    ]
    fig.legend(handles=handles, fontsize=PT - 0.2, frameon=False,
               loc='upper center', bbox_to_anchor=(0.56, 0.995), ncol=4,
               handlelength=0.9, columnspacing=0.65, handletextpad=0.3,
               borderaxespad=0.1)

    out_path = Path(args.outfile)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = out_path.with_suffix('.out')
    receipt.write_text(
        f'{out_path.name}: {WIDTH:.2f}in x {HEIGHT:.2f}in @ 300 DPI '
        f'({round(WIDTH * 300)}x{round(HEIGHT * 300)} px), Draft 4, '
        f'fonts {PT} pt at print size\n'
        + '\n'.join(
            f'  {r[0].replace(chr(10), " ")}: BCB={r[2]:.4f} ({r[2]-r[4]:+.4f}), '
            f'nerve={r[3]:.4f} ({r[3]-r[4]:+.4f}), '
            f'2pi*log(tau)={r[4]:.4f}, cert={r[5]}'
            for r in rows)
        + '\n',
        encoding='utf-8',
    )
    print(f'Wrote {out_path} and {receipt}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
