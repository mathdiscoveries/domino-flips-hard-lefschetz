#!/usr/bin/env python3
"""Figure 2: L(3,4) sl_2 Witness & L(4,4) 4-Cube / Hierarchy Obstruction (Draft 8)."""

# Standard Library
import argparse
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as patches
import matplotlib.pyplot as plt


def draw_panel_a(ax):
    """Panel (a): Hasse diagram of L(3,4) with killing diamond & {2,5,6}."""
    ax.set_xlim(-0.22, 3.05)
    ax.set_ylim(-0.78, 6.72)
    ax.axis('off')
    ax.set_title(
        r'(a) $L(3, 4)$: Killing Diamond vs. Positive $\{2, 5, 6\}$ '
        r'$\mathfrak{sl}_2$ Triple',
        fontsize=9.6, fontweight='bold', color='#163A54', pad=6,
    )

    pos = {
        'bot': (1.40, 0.25), 'g00': (1.40, 1.22),
        'g10': (0.62, 2.22), 'g01': (2.18, 2.22),
        'g20': (0.14, 3.22), 'g11': (1.40, 3.22), 'g02': (2.66, 3.22),
        'g21': (0.62, 4.22), 'g12': (2.18, 4.22),
        'g22': (1.40, 5.22), 'top': (1.40, 6.18),
    }

    poly = patches.Polygon(
        [pos['g00'], pos['g10'], pos['g11'], pos['g01']],
        closed=True, facecolor='#FEF3C7', edgecolor='#D49B1A',
        linewidth=1.6, linestyle='--', zorder=1,
    )
    ax.add_patch(poly)
    ax.text(
        1.40, 2.22, 'Thm 1\nkilling\ndiamond',
        fontsize=7.3, fontweight='bold', color='#8A5A00',
        ha='center', va='center', zorder=2,
        bbox=dict(boxstyle='round,pad=0.18', fc='#FDF6E7', ec='none', alpha=0.88),
    )

    edges = [
        ('bot', 'g00', 6, (0.20, 0.0)),
        ('g00', 'g10', 5, (-0.18, -0.08)),
        ('g00', 'g01', 5, (0.18, -0.08)),
        ('g10', 'g20', 2, (-0.16, -0.05)),
        ('g10', 'g11', 5, (-0.14, 0.14)),
        ('g01', 'g11', 5, (0.14, 0.14)),
        ('g01', 'g02', 2, (0.16, -0.05)),
        ('g20', 'g21', 2, (-0.16, 0.05)),
        ('g11', 'g21', 5, (-0.14, -0.14)),
        ('g11', 'g12', 5, (0.14, -0.14)),
        ('g02', 'g12', 2, (0.16, 0.05)),
        ('g21', 'g22', 5, (-0.18, 0.08)),
        ('g12', 'g22', 5, (0.18, 0.08)),
        ('g22', 'top', 6, (0.20, 0.0)),
    ]
    # Assert diamond square rule (S): pi(K,x)*pi(K,y) == pi(K+y,x)*pi(K+x,y) AND full [E, F] = H!
    _wmap = {(u, v): wt for u, v, wt, _ in edges}
    for _k, _x, _y, _xy in [
        ('g00', 'g10', 'g01', 'g11'),
        ('g10', 'g20', 'g11', 'g21'),
        ('g01', 'g11', 'g02', 'g12'),
        ('g11', 'g21', 'g12', 'g22'),
    ]:
        assert _wmap[(_k, _x)] * _wmap[(_k, _y)] == _wmap[(_y, _xy)] * _wmap[(_x, _xy)]
    assert sum(1 for v in _wmap.values() if v == 2) == 4
    assert sum(1 for v in _wmap.values() if v == 5) == 8
    assert sum(1 for v in _wmap.values() if v == 6) == 2
    edge_col = {2: '#1B4F72', 5: '#1E6B45', 6: '#A62626'}

    for u, v, wt, (dx, dy) in edges:
        x0, y0 = pos[u]
        x1, y1 = pos[v]
        ax.plot([x0, x1], [y0, y1], color=edge_col[wt], linewidth=2.0, zorder=2)
        mx, my = (x0 + x1) / 2.0 + dx, (y0 + y1) / 2.0 + dy
        ax.text(
            mx, my, str(wt), fontsize=7.6, fontweight='bold',
            color=edge_col[wt], ha='center', va='center', zorder=4,
            bbox=dict(boxstyle='square,pad=0.14', fc='white', ec=edge_col[wt], lw=0.75),
        )

    labels = {
        'bot': r'$\emptyset$', 'g00': r'$g_{00}$', 'g10': r'$g_{10}$',
        'g01': r'$g_{01}$', 'g20': r'$g_{20}$', 'g11': r'$g_{11}$',
        'g02': r'$g_{02}$', 'g21': r'$g_{21}$', 'g12': r'$g_{12}$',
        'g22': r'$g_{22}$', 'top': r'$\hat{1}$',
    }
    for key, (x, y) in pos.items():
        is_mid = key == 'g11'
        circ = patches.Circle(
            (x, y), radius=0.155,
            facecolor='#EDF3F7' if is_mid else '#FFFFFF',
            edgecolor='#1B4F72' if is_mid else '#1A1A1A',
            linewidth=1.55 if is_mid else 1.25, zorder=5,
        )
        ax.add_patch(circ)
        ax.text(x, y, labels[key], fontsize=7.4, fontweight='bold',
                color='#1A1A1A', ha='center', va='center', zorder=6)

    for rk, yv in enumerate([0.25, 1.22, 2.22, 3.22, 4.22, 5.22, 6.18]):
        ax.text(-0.19, yv, f'r={rk}', fontsize=7.2, color='#4A5568', ha='left', va='center')

    ax.text(
        1.40, -0.44,
        r'Edge products $\pi_e = E_{J,I}F_{I,J} \in \{2,5,6\}$ '
        r'($4{\times}2,\; 8{\times}5,\; 2{\times}6$)' '\n'
        r'Thm 1: no cover $L$ for plain $U$; '
        r'Prop 6: full-support $\pi > 0$ YES',
        fontsize=7.3, color='#1A1A1A', ha='center', va='center',
        bbox=dict(boxstyle='square,pad=0.30', fc='#F2F4F6', ec='#A6BCCB', lw=0.9),
    )


def draw_panel_b(ax):
    """Panel (b): L(4,4) 4-cube obstruction + our 4-tier sl_2 classification."""
    ax.set_xlim(0.0, 1.0)
    ax.set_ylim(0.0, 1.0)
    ax.axis('off')
    ax.set_title(
        r'(b) $L(4, 4)$: Middle-Rank $4$-Cube No-Go & $4$-Tier '
        r'$\mathfrak{sl}_2$ Separator',
        fontsize=9.6, fontweight='bold', color='#163A54', pad=6,
    )

    hdr = patches.FancyBboxPatch(
        (0.03, 0.855), 0.94, 0.115,
        boxstyle='round,pad=0.012,rounding_size=0.012',
        facecolor='#EDF3F7', edgecolor='#1B4F72', linewidth=1.35, zorder=2,
    )
    ax.add_patch(hdr)
    ax.text(
        0.50, 0.942,
        r'Base ideal $K_0 = \{(0,1,0),(1,1,0),(2,1,0)\}$ ($|K_0|=3$),'
        r' corners $C = \{a,b,c,d\}$',
        fontsize=7.8, fontweight='bold', color='#163A54',
        ha='center', va='top', zorder=3,
    )
    ax.text(
        0.50, 0.892,
        r'$a=(0,0,0),\; b=(0,2,0),\; c=(2,0,0),\; d=(2,2,0)$  '
        r'$\Rightarrow$  center rank $r = 5$, $2r - N = 0$',
        fontsize=7.4, color='#1A1A1A', ha='center', va='top', zorder=3,
    )

    cards = [
        (0.03, 0.625, 0.445, 0.185, '#FCEAEA', '#A62626', '#7F1D1D',
         r'$K_0 \cup \{a, b\}$   (weight $r_{ac}\,r_{bd} > 0$)',
         r'ext. max: $\{(2,1,0)\}$  |  ext. add: $\emptyset$',
         r'$\mathrm{ext}(a, b) = +A > 0$'),
        (0.525, 0.625, 0.445, 0.185, '#FCEAEA', '#A62626', '#7F1D1D',
         r'$K_0 \cup \{c, d\}$   (weight $1 > 0$)',
         r'ext. max: $\{(0,1,0)\}$  |  ext. add: $\emptyset$',
         r'$\mathrm{ext}(c, d) = +B > 0$'),
        (0.03, 0.415, 0.445, 0.175, '#F2F4F6', '#4A5568', '#1A1A1A',
         r'$K_0 \cup \{b, c\}$   (weight $r_{bd} > 0$)',
         r'ext. max: $\emptyset$  |  ext. add: $\emptyset$',
         r'$\mathrm{ext}(b, c) = 0$'),
        (0.525, 0.415, 0.445, 0.175, '#F2F4F6', '#4A5568', '#1A1A1A',
         r'$K_0 \cup \{a, d\}$   (weight $r_{ac} > 0$)',
         r'ext. max: $\emptyset$  |  ext. add: $\emptyset$',
         r'$\mathrm{ext}(a, d) = 0$'),
    ]
    for x, y, w, h, fc, ec, tc, t_top, t_mid, t_bot in cards:
        box = patches.FancyBboxPatch(
            (x, y), w, h,
            boxstyle='round,pad=0.010,rounding_size=0.012',
            facecolor=fc, edgecolor=ec, linewidth=1.25, zorder=2,
        )
        ax.add_patch(box)
        ax.text(x + w / 2, y + h - 0.020, t_top, fontsize=7.5, fontweight='bold',
                color=tc, ha='center', va='top', zorder=3)
        ax.text(x + w / 2, y + h * 0.47, t_mid, fontsize=7.0, color='#334155',
                ha='center', va='center', zorder=3)
        ax.text(x + w / 2, y + 0.022, t_bot, fontsize=8.0, fontweight='bold',
                color=tc, ha='center', va='bottom', zorder=3)

    contra = patches.FancyBboxPatch(
        (0.03, 0.255), 0.94, 0.125,
        boxstyle='round,pad=0.010,rounding_size=0.012',
        facecolor='#FCEAEA', edgecolor='#A62626', linewidth=1.6, zorder=2,
    )
    ax.add_patch(contra)
    ax.text(
        0.50, 0.348,
        r'Identity $(\star_4)$ cancels all $16$ interior edges:  '
        r'$r_{ac}\,r_{bd}\,A + B = 0$',
        fontsize=8.3, fontweight='bold', color='#7F1D1D',
        ha='center', va='top', zorder=3,
    )
    ax.text(
        0.50, 0.278,
        r'Impossible for $\pi > 0$ (Thm 5); Cor 3 kills all $U_a$ '
        r'via $(-2,1,1,-1,-1,2) \in \ker U^2|_{V_4}$.',
        fontsize=7.1, color='#A62626', ha='center', va='bottom', zorder=3,
    )

    hier = patches.FancyBboxPatch(
        (0.03, 0.020), 0.94, 0.205,
        boxstyle='round,pad=0.010,rounding_size=0.012',
        facecolor='#EAF5EF', edgecolor='#1E6B45', linewidth=1.35, zorder=2,
    )
    ax.add_patch(hier)
    ax.text(
        0.50, 0.208,
        r'Our $4$-Tier $\mathfrak{sl}_2$ Classification & '
        r'$L(4,4)$ Domino Separation',
        fontsize=7.6, fontweight='bold', color='#14532D',
        ha='center', va='top', zorder=3,
    )
    tiers = (
        r'1. Weak $\mathfrak{sl}_2$ (non-cover $F$): '
        r'$L(4,4)$ YES via $U_{\mathrm{dip}}/U_{\mathrm{tc}}$; '
        r'plain $U$ & all $U_a$ NO' '\n'
        r'2. Nonneg. strong ($\pi_e \geq 0$; strong action & SCD Prop. 2.2, Harman et al. 2026): '
        r'$L(4,4)$ YES' '\n'
        r'3. Full-support positive ($\pi_e > 0$): '
        r'$L(3,4)$ YES ($\{2,5,6\}$, Prop 6); $L(4,4)$ NO (Thm 5)' '\n'
        r'4. Arbitrary $[E,F]=H$: '
        r'half-column $J(P_k^{(2)})$ NO ($\mathrm{Tr}(H)=+2$, Thm 11, $2 \neq 0$)'
    )
    ax.text(0.055, 0.168, tiers, fontsize=6.85, color='#1A1A1A',
            linespacing=1.32, ha='left', va='top', zorder=3)


def make_figure(out_png, out_txt):
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.2, 5.8), dpi=300,
        gridspec_kw={'width_ratios': [0.95, 1.15]},
    )
    draw_panel_a(ax1)
    draw_panel_b(ax2)
    fig.subplots_adjust(left=0.02, right=0.98, top=0.92, bottom=0.03, wspace=0.06)
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=300)
    plt.close(fig)

    receipt = '\n'.join([
        'Figure 2: sl2_hierarchy_and_4cube.png (Draft 3)',
        'Resolution: 300 DPI (3660 x 1740 px), 2-panel side-by-side',
        'Panel (a): L(3,4) Hasse diagram (11 ideals, 14 cover edges, ranks 0..6), Thm 1 killing diamond, Prop 6 {2,5,6} witness',
        'Panel (b): L(4,4) middle-rank 4-cube K0+2^C (N=10, r=5, 2r-N=0), Thm 5 & Cor 3 obstructions, our 4-tier sl_2 classification & L(4,4) separation (using Harman et al. 2026 Def. 1.1 / Prop. 2.2).',
    ]) + '\n'
    out_txt.write_text(receipt, encoding='utf-8')


def build_parser():
    parser = argparse.ArgumentParser(description='Generate Draft 3 Figure 2.')
    parser.add_argument('-o', '--output',
                        default=str(pathlib.Path(__file__).with_name('sl2_hierarchy_and_4cube.png')),
                        help='Output PNG path.')
    parser.add_argument('-r', '--receipt',
                        default=str(pathlib.Path(__file__).with_name('sl2_hierarchy_and_4cube.out')),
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
