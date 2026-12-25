#!/usr/bin/env python3
"""Figure 3: Width-3 Unimodality Wave (DiffBInv), Half-Col Defect & Parity (Draft 3)."""

# Standard Library
import argparse
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.gridspec as gridspec
import matplotlib.patches as patches
import matplotlib.pyplot as plt


def poly_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)]


def poly_sub(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]


def poly_shift(a, s):
    return [0] * s + list(a)


def compute_width3_data():
    s0 = {2: [1, 1, 1, 1]}
    s2 = {2: [0, 0, 0, 1, 1, 1, 1]}
    rk = {2: [1, 1, 2, 3, 2, 1, 1]}
    for k in range(3, 13):
        s0[k] = poly_add(s0[k - 1], poly_shift(rk[k - 1], 1))
        s2[k] = poly_add(poly_shift(s2[k - 1], 4), poly_shift(rk[k - 1], 3))
        rk[k] = poly_add(
            poly_add(s0[k - 1], poly_shift(s2[k - 1], 4)),
            poly_add(
                poly_shift(rk[k - 1], 1),
                poly_add(poly_shift(rk[k - 1], 2), poly_shift(rk[k - 1], 3)),
            ),
        )
    fk2 = poly_add(s0[2], poly_add(poly_shift(rk[2], 1), poly_shift(rk[2], 2)))
    bk = {k: poly_sub(rk[k], poly_shift(rk[k - 1], 2)) for k in range(3, 8)}
    diff_b = {}
    for k in range(3, 8):
        b = bk[k]
        diff_b[k] = [b[2 * k - 1 - j] - (b[2 * k - 2 - j] if 2 * k - 1 - j > 0 else 0)
                     for j in range(2 * k)]
    return rk, fk2, diff_b


def make_figure(out_png, out_txt):
    rk, fk2, diff_b = compute_width3_data()

    fig = plt.figure(figsize=(12.2, 6.7), dpi=300)
    gs = gridspec.GridSpec(
        2, 2, height_ratios=[1.12, 0.96], hspace=0.40, wspace=0.22,
        left=0.065, right=0.955, top=0.935, bottom=0.075,
    )
    ax1 = fig.add_subplot(gs[0, 0])
    ax2 = fig.add_subplot(gs[0, 1])
    ax3 = fig.add_subplot(gs[1, :])

    ax1.axvline(0, color='#A6BCCB', linestyle=':', linewidth=1.2, zorder=1)
    curves = [
        (rk[2], 3, r'$L(3, 4)$ ($11$)', '#1B4F72', 'o', 2.0),
        (rk[3], 5, r'$L(3, 6)$ ($41$)', '#1E6B45', 's', 2.0),
        (rk[4], 7, r'$L(3, 8)$ ($153$)', '#56B4E9', '^', 2.0),
        (fk2, 4, r'$J(P_2^{(2)})$ ($26$)', '#A62626', 'D', 2.2),
    ]
    for seq, mid, lbl, col, mk, lw in curves:
        xs = [r - mid for r in range(len(seq))]
        ax1.plot(xs, seq, color=col, marker=mk, markersize=4.5, linewidth=lw, label=lbl, zorder=3)
    ax1.annotate(
        r'Defect $+1$ at $r{=}5$ vs $r{=}3$' '\n'
        r'($D_k = q^{2k+1}-q^{2k-1}$, $\mathrm{Tr}(H)=+2$)',
        xy=(1, 5), xytext=(4.80, 17.5), ha='center',
        fontsize=7.2, fontweight='bold', color='#7F1D1D',
        bbox=dict(boxstyle='square,pad=0.26', fc='#FCEAEA', ec='#A62626', lw=1.0),
        arrowprops=dict(arrowstyle='->', color='#A62626', lw=1.25),
        zorder=5,
    )
    ax1.set_title(r'(a) Centered Rank Profiles & Half-Column Defect $D_k(q)$',
                  fontsize=9.4, fontweight='bold', color='#163A54', pad=6)
    ax1.set_xlabel(r'Centered rank $r - N/2$', fontsize=8.5)
    ax1.set_ylabel(r'Level size $d_r$', fontsize=8.5)
    ax1.set_xlim(-7.5, 7.8)
    ax1.set_ylim(0, 30.5)
    ax1.grid(True, linestyle='--', alpha=0.35, zorder=0)
    ax1.legend(loc='upper center', ncol=2, frameon=True, framealpha=0.96,
               fontsize=7.5, columnspacing=0.9, handletextpad=0.45)

    ax2.axhline(0, color='#A6BCCB', linewidth=1.0, zorder=1)
    pal = {
        3: ('#4A5568', 'o', r'$k=3$ ($B_3$)'),
        4: ('#1B4F72', 's', r'$k=4$ (base)'),
        5: ('#1E6B45', '^', r'$k=5$'),
        6: ('#D49B1A', 'D', r'$k=6$'),
        7: ('#A62626', 'v', r'$k=7$'),
    }
    for k in (3, 4, 5, 6, 7):
        col, mk, lbl = pal[k]
        vals = diff_b[k]
        ax2.plot(list(range(len(vals))), vals, color=col, marker=mk,
                 markersize=4.5, linewidth=1.9, label=lbl, zorder=3)
    c52, c64 = diff_b[5][2], diff_b[6][4]
    ax2.annotate(
        r'Shift-$2$ dominance:' '\n' r'$c_{k, j} \leq c_{k+1, j+2}$'
        '\n' rf'($c_{{5,2}}={c52} \leq c_{{6,4}}={c64}$)',
        xy=(4, c64), xytext=(0.15, 84.0),
        fontsize=7.3, fontweight='bold', color='#14532D',
        bbox=dict(boxstyle='square,pad=0.26', fc='#EAF5EF', ec='#1E6B45', lw=1.0),
        arrowprops=dict(arrowstyle='->', color='#1E6B45', lw=1.25),
        zorder=5,
    )
    ax2.set_title(r'(b) Unimodality Wave $c_{k,j} = [(1-q)B_k]_{2k-1-j} \geq 0$ (DiffBInv)',
                  fontsize=9.4, fontweight='bold', color='#163A54', pad=6)
    ax2.set_xlabel(r'Distance $j$ below peak $2k-1$', fontsize=8.5)
    ax2.set_ylabel(r'Centered difference $c_{k, j}$', fontsize=8.5)
    ax2.set_xlim(-0.4, 13.4)
    ax2.set_ylim(-4, 114)
    ax2.grid(True, linestyle='--', alpha=0.35, zorder=0)
    ax2.legend(loc='upper right', ncol=2, frameon=True, framealpha=0.96,
               fontsize=7.3, columnspacing=0.8, handletextpad=0.45)

    ks = list(range(2, 13))
    r_stars = []
    for col_idx, k in enumerate(ks):
        bits = [rk[k][r] % 2 for r in range(6)]
        r_star = bits.index(0)
        r_stars.append((k, r_star, rk[k][r_star]))
        for r in range(6):
            val = bits[r]
            if r == r_star:
                fc, tc = '#A62626', 'white'
            elif val == 0:
                fc, tc = '#FDF6E7', '#8A5A00'
            else:
                fc, tc = '#EDF3F7', '#1B4F72'
            rect = patches.Rectangle(
                (col_idx - 0.45, r - 0.43), 0.90, 0.86,
                facecolor=fc, edgecolor='#A6BCCB', linewidth=0.75, zorder=2,
            )
            ax3.add_patch(rect)
            txt = '0*' if r == r_star else str(val)
            ax3.text(col_idx, r, txt, fontsize=8.2,
                     fontweight='bold' if r == r_star else 'normal',
                     color=tc, ha='center', va='center', zorder=3)

    ax3.plot([1.50, 1.50], [-0.52, 5.52], color='#163A54', linestyle='--', linewidth=1.4, zorder=4)
    ax3.plot([9.50, 9.50], [-0.52, 5.52], color='#163A54', linestyle='--', linewidth=1.4, zorder=4)
    ax3.text(
        5.50, 5.76,
        r'Exact period-$8$ cycle ($k = 4 \dots 11$; $v_{12} \equiv v_4$ '
        r'in $\mathbb{F}_2[q]/(q^6)$)  |  red $0^*$ = first even $r^*(k)$',
        fontsize=8.0, fontweight='bold', color='#163A54', ha='center', va='bottom',
    )
    ax3.set_title(
        r'(c) Theorem 12 All-$k \geq 2$ Negation-Paired SCD Obstruction: '
        r'$R_k(q)\;\mathrm{mod}\;(2, q^6)$',
        fontsize=9.4, fontweight='bold', color='#163A54', pad=18,
    )
    ax3.set_xticks(range(len(ks)))
    ax3.set_xticklabels([f'k={k}\n(3\u00d7{2*k})' for k in ks], fontsize=7.6)
    ax3.set_yticks(range(6))
    ax3.set_yticklabels([f'r={r}' for r in range(6)], fontsize=8.0)
    ax3.set_xlim(-0.6, len(ks) - 0.4)
    ax3.set_ylim(-0.55, 5.65)
    for sp in ('top', 'right'):
        ax3.spines[sp].set_visible(False)

    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=300)
    plt.close(fig)

    receipt = '\n'.join([
        'Figure 3: width3_unimodality_and_parity.png (Draft 3)',
        'Resolution: 300 DPI (3660 x 2010 px), 3-panel layout',
        f'Panel (a): Centered profiles L(3,4)={sum(rk[2])}, L(3,6)={sum(rk[3])}, L(3,8)={sum(rk[4])}, J(P_2^(2))={sum(fk2)}',
        f'Panel (b): Centered differences diffB(k, j) >= 0 for k=3..7; c_(5,2)={diff_b[5][2]} <= c_(6,4)={diff_b[6][4]}',
        f'Panel (c): Period-8 R_k mod (2, q^6) for k=2..12; r*(k)={[x[1] for x in r_stars]}',
    ]) + '\n'
    out_txt.write_text(receipt, encoding='utf-8')


def build_parser():
    parser = argparse.ArgumentParser(description='Generate Draft 3 Figure 3.')
    parser.add_argument('-o', '--output',
                        default=str(pathlib.Path(__file__).with_name('width3_unimodality_and_parity.png')),
                        help='Output PNG path.')
    parser.add_argument('-r', '--receipt',
                        default=str(pathlib.Path(__file__).with_name('width3_unimodality_and_parity.out')),
                        help='Output receipt path.')
    parser.add_argument('-q', '--quiet', action='store_true', help='Suppress stdout.')
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    make_figure(pathlib.Path(args.output), pathlib.Path(args.receipt))
    if not args.quiet:
        sys.stdout.write(f'Wrote {args.output} and {args.receipt}\n')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
