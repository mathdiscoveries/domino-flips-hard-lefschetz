#!/usr/bin/env python3
"""Figure 4: Certified 28-Board Frontier & Minimal Degree-(1,2) Rescue (Draft 4)."""

# Standard Library
import argparse
import json
import pathlib
import sys

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt


def make_figure(out_png, out_txt):
    nums_path = pathlib.Path(__file__).resolve().parent.parent / 'numbers.json'
    nums_doc = json.loads(nums_path.read_text(encoding='utf-8'))
    vals = {k: int(v['raw']) for k, v in nums_doc['values'].items() if str(v.get('raw', '')).lstrip('-').isdigit()}
    assert vals['dim_i3_new_h'] == 47 and vals['dim_i3_new_c'] == 35
    assert vals['w2_rescue_9_h'] == 907 and vals['w2_rescue_15_h'] == 1009 and vals['w2_rescue_17_h'] == 1046
    assert vals['w2_rescue_11_h'] == 1079 and vals['w2_rescue_11_c'] == 1091
    assert vals['w2_rescue_9_c'] == 931 and vals['w2_rescue_15_c'] == 1033 and vals['w2_rescue_17_c'] == 1070

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(12.2, 5.15), dpi=300,
        gridspec_kw={'width_ratios': [1.32, 0.92]},
    )

    boards = [
        ('3\u00d74', 6, 11, 'odd_even', True, 0.9, -12),
        ('4\u00d74', 10, 36, 'even_sq', True, -1.3, -15),
        ('3\u00d76', 10, 41, 'odd_even', True, 0.9, 10),
        ('4\u00d75', 14, 95, 'odd_even', True, 0.9, -13),
        ('3\u00d78', 14, 153, 'odd_even', True, -2.5, 11),
        ('4\u00d76', 18, 281, 'even_rect', False, 0.9, -13),
        ('3\u00d710', 18, 571, 'odd_even', True, -2.6, 10),
        ('4\u00d77', 22, 781, 'odd_even', True, 0.9, -13),
        ('3\u00d712', 22, 2131, 'odd_even', True, -2.8, 10),
        ('5\u00d76', 26, 1183, 'odd_even', True, 0.0, -14),
        ('4\u00d78', 26, 2245, 'even_rect', False, 3.6, 0),
        ('3\u00d714', 26, 7953, 'odd_even', True, -2.9, 10),
        ('4\u00d79', 30, 6336, 'odd_even', True, 0.0, -14),
        ('3\u00d716*', 30, 29681, 'odd_even', True, -3.2, 10),
        ('4\u00d710', 34, 18061, 'even_rect', False, 0.0, 13),
        ('6\u00d76', 35, 6728, 'even_sq', True, 0.0, -15),
        ('5\u00d78 / 8\u00d75\u2020', 38, 14824, 'odd_even', True, -3.4, -15),
    ]

    w3_pts = [(b[1], b[2]) for b in boards if b[0].startswith('3\u00d7')]
    ax1.plot([p[0] for p in w3_pts], [p[1] for p in w3_pts],
             color='#A6BCCB', linestyle='--', linewidth=1.35, zorder=1,
             label=r'Width-$3$ family (OEIS A001835)')

    styles = {
        'odd_even': ('#1B4F72', 'o', r'Odd$\times$even (HL + SCD)'),
        'even_sq': ('#D49B1A', 'D', r'Even square (plain $U$ fails; SCD YES)'),
        'even_rect': ('#1E6B45', '^', r'Non-sq. even (all-pairs env. PASS)'),
    }
    for kind, (col, mk, lbl) in styles.items():
        pts = [b for b in boards if b[3] == kind]
        ax1.scatter([p[1] for p in pts], [p[2] for p in pts],
                    c=col, marker=mk, s=56, edgecolors='#163A54', linewidths=0.75,
                    label=lbl, zorder=4)

    for lbl, n_h, l_sz, kind, _, dx, dy in boards:
        col = styles[kind][0]
        if kind == 'even_sq':
            col = '#8A5A00'
        ax1.annotate(
            lbl, xy=(n_h, l_sz), xytext=(dx * 5.2, dy),
            textcoords='offset points', fontsize=7.1, fontweight='bold',
            color=col, ha='center', va='center', zorder=5,
            bbox=dict(boxstyle='square,pad=0.14', fc='white', ec='none', alpha=0.88),
        )

    ax1.text(
        4.6, 48000.0,
        r'27 shared oriented boards + *3$\times$16 ($U_{\mathrm{dip}}, U_{\mathrm{tc}}$ only)' '\n'
        r'+ $\dagger$8$\times$5 ($U_{\mathrm{sd},\times}$ only); 15/15 exact SCDs',
        fontsize=6.9, color='#163A54', ha='left', va='top',
        bbox=dict(boxstyle='square,pad=0.24', fc='#F5F7FA', ec='#A6BCCB', lw=0.8),
        zorder=5,
    )

    ax1.set_yscale('log')
    ax1.set_xlim(3.5, 41.0)
    ax1.set_ylim(5.5, 90000.0)
    ax1.set_xlabel(r'Lattice height $N = |P_{m, n}|$', fontsize=8.8)
    ax1.set_ylabel(r'Number of domino tilings $|L(m, n)|$ (log scale)', fontsize=8.8)
    ax1.set_title(
        r'(a) Certified $28$-Board Operator Frontiers ($U_{\mathrm{dip}}/U_{\mathrm{tc}}$ vs. $U_{\mathrm{sd},\times}$)',
        fontsize=8.9, fontweight='bold', color='#163A54', pad=6,
    )
    ax1.grid(True, which='major', linestyle='--', alpha=0.35, zorder=0)
    ax1.legend(loc='lower right', frameon=True, framealpha=0.96, fontsize=7.2)

    cands = [
        ('[3]\nMIN PASS', 3, '#1E6B45'),
        ('[5]\nFAIL', 5, '#A62626'),
        ('[7]\nFAIL', 7, '#A62626'),
        ('[9]\nPASS', 9, '#1B4F72'),
        ('[11]\nPASS', 11, '#1B4F72'),
        ('[15]\nPASS', 15, '#1B4F72'),
        ('[17]\nPASS', 17, '#1B4F72'),
    ]
    xs = list(range(len(cands)))
    hs = [c[1] for c in cands]
    cols = [c[2] for c in cands]
    bars = ax2.bar(xs, hs, width=0.62, color=cols, edgecolor='#163A54', linewidth=0.85, zorder=3)
    for bar, (_, h_val, col) in zip(bars, cands):
        ax2.text(bar.get_x() + bar.get_width() / 2.0, h_val + 0.45, str(h_val),
                 fontsize=8.0, fontweight='bold', color=col, ha='center', va='bottom', zorder=4)

    ax2.annotate(
        r'Unique minimal rescue: $W_2 = [3]$' '\n'
        r'For the presentation of Sec. 3.5:' '\n'
        rf'$\dim I_3^{{\mathrm{{new}}}}(h_3)={vals["dim_i3_new_h"]},\; (c_3)={vals["dim_i3_new_c"]}$' '\n'
        r'$I_4^{\mathrm{new}} \supseteq [21]^{\oplus 2}$',
        xy=(0.12, 4.4), xytext=(0.35, 13.0),
        fontsize=7.3, fontweight='bold', color='#14532D',
        bbox=dict(boxstyle='square,pad=0.30', fc='#EAF5EF', ec='#1E6B45', lw=1.1),
        arrowprops=dict(arrowstyle='->', color='#1E6B45', lw=1.3),
        zorder=5,
    )
    ax2.text(
        3.0, 20.6,
        r'Commutative generation requires $\dim W_2^{\mathrm{comm}} \geq 48$ (off-scale above)',
        fontsize=7.1, color='#4A5568', ha='center', va='center',
        bbox=dict(boxstyle='square,pad=0.22', fc='#F2F4F6', ec='#A6BCCB', lw=0.85),
    )

    ax2.set_xticks(xs)
    ax2.set_xticklabels([c[0] for c in cands], fontsize=7.4)
    ax2.set_ylabel(r'Generator dimension $\dim W_2$ (linear)', fontsize=8.8)
    ax2.set_ylim(0, 22.4)
    ax2.set_title(r'(b) Thm 14(2): Single-Irrep $W_2$, Degree-$3$ Deficits ($V_1=[9]\oplus[3]$)',
                  fontsize=8.8, fontweight='bold', color='#163A54', pad=6)
    ax2.grid(True, axis='y', linestyle='--', alpha=0.35, zorder=0)

    fig.subplots_adjust(left=0.065, right=0.975, top=0.90, bottom=0.125, wspace=0.18)
    out_png.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_png, dpi=300)
    plt.close(fig)

    receipt = '\n'.join([
        'Figure 4: operator_frontier_and_scds.png (Draft 4)',
        'Resolution: 300 DPI (3660 x 1545 px), 2-panel side-by-side',
        'Panel (a): 27 shared oriented boards + 3x16 (U_dip, U_tc only) + 8x5 (U_{sd,x} only); 15/15 exact SCDs.',
        'Panel (b): Zero-anchored linear bar chart of single-irrep W_2 candidates isolating W_2=[3] (for the presentation of Sec. 3.5: dim I_3^new(h_3)=47, (c_3)=35, I_4^new >= [21]^2).',
    ]) + '\n'
    out_txt.write_text(receipt, encoding='utf-8')


def build_parser():
    parser = argparse.ArgumentParser(description='Generate Draft 4 Figure 4.')
    parser.add_argument('-o', '--output',
                        default=str(pathlib.Path(__file__).with_name('operator_frontier_and_scds.png')),
                        help='Output PNG path.')
    parser.add_argument('-r', '--receipt',
                        default=str(pathlib.Path(__file__).with_name('operator_frontier_and_scds.out')),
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
