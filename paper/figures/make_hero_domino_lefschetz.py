#!/usr/bin/env python3
"""Page-1 Panoramic Hero Graphic for domino-lefschetz Draft 3 (1:1 print scale, 300 DPI)."""

# Standard Library
import argparse
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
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


def compute_diff_b():
    s0 = {2: [1, 1, 1, 1]}
    s2 = {2: [0, 0, 0, 1, 1, 1, 1]}
    rk = {2: [1, 1, 2, 3, 2, 1, 1]}
    for k in range(3, 8):
        s0[k] = poly_add(s0[k - 1], poly_shift(rk[k - 1], 1))
        s2[k] = poly_add(poly_shift(s2[k - 1], 4), poly_shift(rk[k - 1], 3))
        rk[k] = poly_add(
            poly_add(s0[k - 1], poly_shift(s2[k - 1], 4)),
            poly_add(
                poly_shift(rk[k - 1], 1),
                poly_add(poly_shift(rk[k - 1], 2), poly_shift(rk[k - 1], 3)),
            ),
        )
    diff_b = {}
    for k in range(4, 8):
        b = poly_sub(rk[k], poly_shift(rk[k - 1], 2))
        diff_b[k] = [b[2 * k - 1 - j] - (b[2 * k - 2 - j] if 2 * k - 1 - j > 0 else 0)
                     for j in range(2 * k)]
    return diff_b


def draw_panel_a(ax):
    """Panel A: L(3,4) Hasse diagram with killing diamond & {2,5,6} witness."""
    ax.set_xlim(-0.15, 2.95)
    ax.set_ylim(-0.12, 6.45)
    ax.axis('off')
    ax.set_title(r'(A) $L(3,4)$ $\{2,5,6\}$ $\mathfrak{sl}_2$',
                 fontsize=7.9, fontweight='bold', color='#163A54', pad=3)

    pos = {
        'bot': (1.40, 0.25), 'g00': (1.40, 1.20),
        'g10': (0.60, 2.22), 'g01': (2.20, 2.22),
        'g20': (0.10, 3.22), 'g11': (1.40, 3.22), 'g02': (2.70, 3.22),
        'g21': (0.60, 4.22), 'g12': (2.20, 4.22),
        'g22': (1.40, 5.20), 'top': (1.40, 6.15),
    }
    poly = patches.Polygon(
        [pos['g00'], pos['g10'], pos['g11'], pos['g01']],
        closed=True, facecolor='#FEF3C7', edgecolor='#D49B1A',
        linewidth=1.1, linestyle='--', zorder=1,
    )
    ax.add_patch(poly)
    ax.text(1.40, 2.21, 'Thm 1\nkill', fontsize=6.4, fontweight='bold',
            color='#8A5A00', ha='center', va='center', zorder=2)

    edges = [
        ('bot', 'g00', 6), ('g00', 'g10', 5), ('g00', 'g01', 5),
        ('g10', 'g20', 2), ('g10', 'g11', 5), ('g01', 'g11', 5), ('g01', 'g02', 2),
        ('g20', 'g21', 2), ('g11', 'g21', 5), ('g11', 'g12', 5), ('g02', 'g12', 2),
        ('g21', 'g22', 5), ('g12', 'g22', 5), ('g22', 'top', 6),
    ]
    _wmap = {(u, v): w for u, v, w in edges}
    for _k, _x, _y, _xy in [
        ('g00', 'g10', 'g01', 'g11'),
        ('g10', 'g20', 'g11', 'g21'),
        ('g01', 'g11', 'g02', 'g12'),
        ('g11', 'g21', 'g12', 'g22'),
    ]:
        assert _wmap[(_k, _x)] * _wmap[(_k, _y)] == _wmap[(_y, _xy)] * _wmap[(_x, _xy)]
    ec = {2: '#1B4F72', 5: '#1E6B45', 6: '#A62626'}
    for u, v, w in edges:
        ax.plot([pos[u][0], pos[v][0]], [pos[u][1], pos[v][1]],
                color=ec[w], lw=1.45, zorder=2)

    for k, (x, y) in pos.items():
        mid = (k == 'g11')
        ax.scatter([x], [y], s=26 if mid else 18,
                   c='#EDF3F7' if mid else '#FFFFFF',
                   edgecolors='#1B4F72' if mid else '#1A1A1A',
                   linewidths=1.0, zorder=4)

    # Edge-product labels placed cleanly away from outer/inner/top-bottom edges
    ax.text(1.66, 0.52, '6', fontsize=7.4, fontweight='bold', color='#A62626')
    ax.text(1.88, 1.56, '5', fontsize=7.4, fontweight='bold', color='#1E6B45')
    ax.text(0.16, 2.52, '2', fontsize=7.4, fontweight='bold', color='#1B4F72')


def draw_panel_b(ax):
    """Panel B: L(4,4) 4-cube obstruction & 4-tier sl_2 separator."""
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    ax.set_title(r'(B) $L(4,4)$ $4$-Cube No-Go',
                 fontsize=7.9, fontweight='bold', color='#163A54', pad=3)

    b1 = patches.FancyBboxPatch(
        (0.02, 0.61), 0.96, 0.35,
        boxstyle='round,pad=0.015,rounding_size=0.04',
        fc='#FCEAEA', ec='#A62626', lw=1.1,
    )
    ax.add_patch(b1)
    ax.text(0.50, 0.85, r'$r_{ac} r_{bd} A + B = 0$',
            fontsize=8.0, fontweight='bold', color='#A62626',
            ha='center', va='center')
    ax.text(0.50, 0.70, r'No $\pi_e > 0$ (Thm 5); $U_a$ fails HL',
            fontsize=6.6, color='#1A1A1A', ha='center', va='center')

    b2 = patches.FancyBboxPatch(
        (0.02, 0.04), 0.96, 0.51,
        boxstyle='round,pad=0.015,rounding_size=0.04',
        fc='#EAF5EF', ec='#1E6B45', lw=1.0,
    )
    ax.add_patch(b2)
    rows = [
        (0.44, r'Weak $\mathfrak{sl}_2$ ($U_{\mathrm{tc}}$)', 'YES', '#1E6B45'),
        (0.29, r'Strong ($\pi \geq 0$, SCD)', 'YES', '#1E6B45'),
        (0.14, r'Positive ($\pi > 0$)', 'NO', '#A62626'),
    ]
    for yy, lhs, rhs, rcol in rows:
        ax.text(0.06, yy, lhs, fontsize=6.7, color='#1A1A1A', ha='left', va='center')
        ax.text(0.94, yy, rhs, fontsize=6.9, fontweight='bold', color=rcol, ha='right', va='center')


def draw_panel_c(ax, diff_b):
    """Panel C: Width-3 unimodality wave c_{k,j} >= 0 (DiffBInv)."""
    ax.axhline(0, color='#A6BCCB', lw=0.8, zorder=1)
    pal = {
        4: ('#1B4F72', 's', 'k=4'),
        5: ('#1E6B45', '^', 'k=5'),
        6: ('#D49B1A', 'D', 'k=6'),
        7: ('#A62626', 'o', 'k=7'),
    }
    for k in (4, 5, 6, 7):
        col, mk, lbl = pal[k]
        vals = diff_b[k]
        ax.plot(range(len(vals)), vals, color=col, marker=mk,
                markersize=2.5, lw=1.35, label=lbl, zorder=3)
    ax.set_title(r'(C) $L(3,2k)$ Unimodality',
                 fontsize=7.9, fontweight='bold', color='#163A54', pad=3)
    ax.set_xlabel(r'Offset $j$', fontsize=7.4, labelpad=1)
    ax.set_ylabel(r'$c_{k,j} \geq 0$', fontsize=7.4, labelpad=1)
    ax.set_xlim(-0.4, 13.5)
    ax.set_ylim(-5, 82)
    ax.set_xticks([0, 4, 8, 12])
    ax.set_yticks([0, 40, 80])
    ax.tick_params(labelsize=7.0, pad=1.5)
    ax.grid(True, linestyle='--', alpha=0.3, zorder=0)
    ax.legend(loc='upper right', frameon=False, fontsize=6.8,
              handlelength=1.2, labelspacing=0.16, borderpad=0.1)
    for sp in ('top', 'right'):
        ax.spines[sp].set_visible(False)


def draw_panel_d(ax):
    """Panel D: 28-board dipole frontier up to 3x16 (29,681)."""
    w3 = [(6, 11), (10, 41), (14, 153), (18, 571), (22, 2131), (26, 7953), (30, 29681)]
    oe = [(14, 95), (22, 781), (26, 1183), (30, 6336), (38, 14824)]
    sq = [(10, 36), (35, 6728)]
    er = [(18, 281), (26, 2245), (34, 18061)]

    ax.plot([p[0] for p in w3], [p[1] for p in w3],
            color='#A6BCCB', ls='--', lw=1.1, zorder=1)
    ax.scatter([p[0] for p in w3 + oe], [p[1] for p in w3 + oe],
               c='#1B4F72', marker='o', s=17, edgecolors='#163A54', lw=0.5,
               label='Odd×even', zorder=3)
    ax.scatter([p[0] for p in sq], [p[1] for p in sq],
               c='#D49B1A', marker='D', s=19, edgecolors='#163A54', lw=0.5,
               label='Even sq.', zorder=4)
    ax.scatter([p[0] for p in er], [p[1] for p in er],
               c='#1E6B45', marker='^', s=19, edgecolors='#163A54', lw=0.5,
               label='Even rect.', zorder=4)

    ax.annotate('3×16', xy=(29.2, 29681), xytext=(14.5, 22000),
                fontsize=7.0, fontweight='bold', color='#1B4F72',
                arrowprops=dict(arrowstyle='->', color='#1B4F72', lw=0.8, shrinkB=2))
    ax.annotate('6×6', xy=(35, 5200), xytext=(31.0, 900),
                fontsize=7.0, fontweight='bold', color='#8A5A00',
                arrowprops=dict(arrowstyle='->', color='#D49B1A', lw=0.8, shrinkB=2))

    ax.set_yscale('log')
    ax.set_xlim(3.5, 41.5)
    ax.set_ylim(6, 80000)
    ax.set_xticks([10, 20, 30, 40])
    ax.set_yticks([10, 1000, 100000])
    ax.set_yticklabels([r'$10^1$', r'$10^3$', r'$10^5$'])
    ax.tick_params(labelsize=7.0, pad=1.5)
    ax.set_title(r'(D) $28$-Board $U_{\mathrm{tc}}$ Frontier',
                 fontsize=7.9, fontweight='bold', color='#163A54', pad=3)
    ax.set_xlabel(r'Height $N$', fontsize=7.4, labelpad=1)
    ax.set_ylabel(r'$|L(m,n)|$', fontsize=7.4, labelpad=1)
    ax.grid(True, which='major', linestyle='--', alpha=0.3, zorder=0)
    ax.legend(loc='lower right', frameon=False, fontsize=6.6,
              handletextpad=0.2, labelspacing=0.14, borderpad=0.08)
    for sp in ('top', 'right'):
        ax.spines[sp].set_visible(False)


def make_figure(out_png, out_txt):
    diff_b = compute_diff_b()
    fig = plt.figure(figsize=(6.51, 1.74), dpi=300, facecolor='white')
    gs = fig.add_gridspec(
        1, 4, width_ratios=[0.84, 1.18, 1.02, 1.10],
        left=0.025, right=0.985, top=0.845, bottom=0.195, wspace=0.33,
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])
    ax_d = fig.add_subplot(gs[0, 3])

    draw_panel_a(ax_a)
    draw_panel_b(ax_b)
    draw_panel_c(ax_c, diff_b)
    draw_panel_d(ax_d)

    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=300, facecolor='white')
    plt.close(fig)

    receipt = '\n'.join([
        'Page-1 Hero Graphic: hero_domino_lefschetz.png',
        'Dimensions: 6.51 x 1.74 in at 300 DPI (1953 x 522 px, AR 3.74:1, 1:1 print scale)',
        'Panel (A): L(3,4) Hasse diagram with Thm 1 killing diamond and {2,5,6} positive sl_2 witness',
        'Panel (B): L(4,4) middle-rank 4-cube contradiction r_ac r_bd A + B = 0 and 4-tier sl_2 separator',
        'Panel (C): Width-3 unimodality wave c_{k,j} >= 0 for k=4..7 (DiffBInv)',
        'Panel (D): Certified 28-board U_tc/U_dip operator frontier from 3x4 (11) to 3x16 (29,681)',
    ]) + '\n'
    out_txt.write_text(receipt, encoding='utf-8')


def build_parser():
    parser = argparse.ArgumentParser(description='Generate Draft 3 Page-1 hero graphic.')
    parser.add_argument('-o', '--output',
                        default=str(pathlib.Path(__file__).with_name('hero_domino_lefschetz.png')),
                        help='Output PNG path.')
    parser.add_argument('-r', '--receipt',
                        default=str(pathlib.Path(__file__).with_name('hero_domino_lefschetz.out')),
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
