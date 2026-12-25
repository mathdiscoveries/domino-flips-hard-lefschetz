#!/usr/bin/env python3
"""Figure 1: Three-column Discovery & Proof Architecture (Draft 3, 300 DPI)."""

# Standard Library
import argparse
import html
import pathlib
import subprocess
import sys

# Third Party
from PIL import Image


def esc(text):
    """XML-escape text for clean SVG embedding."""
    return html.escape(text, quote=False)


def svg_card(x, y, w, h, title, lines, fc, ec, tc):
    """Return SVG markup for one flat-left-accent schematic card."""
    out = [
        f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="6" ry="6" '
        f'fill="{fc}" stroke="{ec}" stroke-width="1.6"/>',
        f'<rect x="{x}" y="{y}" width="6" height="{h}" rx="2" ry="2" '
        f'fill="{ec}"/>',
        f'<text x="{x + 15}" y="{y + 21}" font-family="Helvetica, Arial, '
        f'sans-serif" font-size="12.5" font-weight="bold" fill="{tc}">'
        f'{esc(title)}</text>',
    ]
    yy = y + 40
    for ln in lines:
        out.append(
            f'<text x="{x + 15}" y="{yy}" font-family="Helvetica, Arial, '
            f'sans-serif" font-size="10.9" fill="#1e293b">{esc(ln)}</text>'
        )
        yy += 17.5
    return '\n'.join(out)


def svg_arrow(x0, y0, x1, color):
    """Return SVG markup for a clean horizontal connector arrow."""
    hx = x1 - 8
    return (
        f'<line x1="{x0}" y1="{y0}" x2="{hx}" y2="{y0}" '
        f'stroke="{color}" stroke-width="2.2"/>'
        f'<polygon points="{x1},{y0} {hx},{y0 - 5} {hx},{y0 + 5}" '
        f'fill="{color}"/>'
    )


def build_svg():
    """Assemble the complete 1260 x 724 SVG schematic."""
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1260" height="724" '
        'viewBox="0 0 1260 724">',
        '<rect x="0" y="0" width="1260" height="724" fill="#ffffff"/>',
        '<text x="630" y="32" text-anchor="middle" font-family="Helvetica, '
        'Arial, sans-serif" font-size="17.5" font-weight="bold" '
        'fill="#163A54">Discovery &amp; Proof Architecture: Rectangular '
        'Domino Flip Lattices L(m, n) (m, n \u2265 3, mn even)</text>',
    ]

    cols = [
        (20, 382, '(i) What Was Found', '#1B4F72'),
        (439, 382, '(ii) How It Was Found', '#1E6B45'),
        (858, 382, '(iii) Proof & Verification Boundary', '#8A5A00'),
    ]
    for cx, cw, lbl, col in cols:
        parts.append(
            f'<rect x="{cx}" y="48" width="{cw}" height="34" rx="4" ry="4" '
            f'fill="{col}"/>'
        )
        parts.append(
            f'<text x="{cx + cw // 2}" y="70" text-anchor="middle" '
            f'font-family="Helvetica, Arial, sans-serif" font-size="13.5" '
            f'font-weight="bold" fill="#ffffff">{esc(lbl)}</text>'
        )

    rows = [
        (
            94, 174, '#EAF5EF', '#1E6B45', '#14532D',
            'Algebraic & Width-3 Theorems (Tracks 1\u20134)',
            [
                '\u2022 Thm 1, Cor 2 & 3: No cover/Hasse L for [U,L]=H or',
                '  [U_a,L]=H; all-ring 4\u00d74 plaquette HL fail (r = 2, 4).',
                '\u2022 Thm 4, Thm 5, Prop 6: All-s 2s-cube, 4\u00d74 \u03c0 > 0',
                '  no-go, and 3\u00d74 {2, 5, 6} positive sl_2 witness.',
                '\u2022 Thm 8: Exact all-(m, n) U_tc transpose covariance.',
                '\u2022 Thm 10\u201312: All-k \u2265 2 L(3, 2k) rank-unimodality,',
                '  half-col Tr(H) = +2 no-go, and all-k \u03c4-SCD no-go.',
            ],
            'Farkas, 2s-Cubes, q-Annihilation & Mod-2 Transfer',
            [
                '\u2022 Rational Farkas certs exposed min-element opposite',
                '  covers; mirror & (-2,1,1,-1,-1,2) kill 4\u00d74 U_a.',
                '\u2022 3-cube ratio law \u21d2 universal 2s-cube cancellation.',
                '\u2022 Half-col defect D_k = q^(2k+1) \u2212 q^(2k\u22121) drives',
                '  R_(k+2); B_k = R_k \u2212 q^2 R_(k\u22121) closes DiffBInv(k).',
                '\u2022 Tr(H) = +2 kills arbitrary [E, F] = H on J(P_k^(2)).',
                '\u2022 Period-8 F_2[q]/(q^6) transfer kills \u03c4-SCDs.',
            ],
            'PURE-KERNEL LEAN 4 + MATHLIB (DominoLefschetz)',
            [
                '\u2022 12 main + 4 supporting + 26 partial + 17 structural =',
                '  59 compared declarations in Lean v4.35.0 (10/14 main,',
                '  3/3 lemmas; 510 verified decls; 304 Sanity).',
                '\u2022 0 sorry; 0 native_decide; standard 3 axioms only.',
                '\u2022 All-(m,n) height-to-ideal bijection (Prop 19) proved',
                '  in Lean; 9-board planar cross-check in compute.py.',
            ],
        ),
        (
            280, 140, '#EDF3F7', '#1B4F72', '#163A54',
            '2-Torsion, Gordan Dual & Transfer (Tracks 2 & 5)',
            [
                '\u2022 Prop 7: (\u2102^\u00d7)^E 2-torsion t = rk_Q \u2212 rk_(F_2)',
                '  (t = 0, 8, 9, 43, 82, 188), B_3 lift kill, 2a\u00d72b',
                '  rank-1 asymmetry, width(P_(3,2k))=k, 3\u00d76 Gordan dual.',
                '\u2022 Thm 14: All-\u2102 degree-1 [9]\u2295[3] no-go; unique minimal',
                '  rescue W_2 = [3] \u2282 \u039b^2([9]) (new cubic dim 47/35; I_4\u2287[21]^2).',
            ],
            'SNF Algebra, Chart-Free M_5 & Exact Relaxation',
            [
                '\u2022 \u2124-SNF on B_3 ([1^5, 2]) & exact Q/F_2 matrix ranks.',
                '\u2022 1,340-step integer Agmon\u2013Motzkin relaxation on',
                '  2,447 \u00d7 1,153 cone (rank 1,150) of L(3, 6).',
                '\u2022 Chart-free M_5 rank-12 proof on P^2 \u00d7 P^2 \u00d7 P^1.',
                '\u2022 Clebsch\u2013Gordan sweep over single-irrep W_2.',
            ],
            'WRITTEN + PARTIAL LEAN (EXTERNAL BARRIERS)',
            [
                '\u2022 Prop 7 (17 Lean sub-theorems) & Thm 14 (3 Lean',
                '  sub-theorems) in Sec. 3; barriers documented.',
                '\u2022 Hermetic pure-integer compute.py (0 floats).',
                '\u2022 Verified exact rank, cross-ratio, and representation',
                '  identities; negative control mutations rejected.',
            ],
        ),
        (
            432, 134, '#FDF6E7', '#D49B1A', '#8A5A00',
            '28-Board Frontier & 15/15 SCDs (Tracks 3 & 4)',
            [
                '\u2022 Prop 9: Linear 1+D+D\u0304 collapse; U_naive fails on',
                '  10/14 edges (3\u00d74); U_(sd,\u00d7) & U_(sd,+) covariant.',
                '\u2022 Prop 9: U_dip & U_tc pass 28/28 boards to 3\u00d716',
                '  (29,681 tilings) & 4\u00d710 (595/595 rank pairs).',
                '\u2022 Prop 13: Local SCD barriers & 15/15 exact SCDs.',
            ],
            'Dual-Prime C99 Verifiers & Simultaneous Flow',
            [
                '\u2022 Dual-prime C99 unimodal-envelope verifier over',
                '  P_1 = 10^9 + 7, P_2 = 10^9 + 9 + exact Q on 4\u00d74, 4\u00d76.',
                '\u2022 Dual-prime checks (10^9 + 33, 10^9 + 87) on U_(sd,\u00d7).',
                '\u2022 Middle-outward Dinic max-flow certifies 15/15 SCDs.',
                '\u2022 Zero-float compute.py (0 floats, 0 ast.Div).',
            ],
            'EMPIRICAL FRONTIERS (SCALE BARRIERS)',
            [
                '\u2022 Prop 9 (5 Lean sub-theorems) & Prop 13 (1 Lean',
                '  sub-theorem) via C99/flow runs & compute.py (Sec. 4).',
                '\u2022 Finite scope: 28/28 boards & 15/15 SCDs (14 shapes',
                '  up to transpose); negative mutations rejected.',
                '\u2022 No all-(m, n) full-rank or all-k SCD proof claimed.',
            ],
        ),
        (
            578, 126, '#F2F4F6', '#4A5568', '#1A1A1A',
            'Open Conjectures A\u2013D (Conjecture 15)',
            [
                '\u2022 Conj A: Odd\u00d7even unitary Peck & general SCD',
                '  (L(3, 2k) unimodality is proved in Thm 10).',
                '\u2022 Conj B: All-(m, n) full rank (U_dip, U_tc, U_(sd,\u00d7)).',
                '\u2022 Conj C: No \u03c0 > 0 past 4\u00d74; signed sl_2 on 4\u00d74.',
                '\u2022 Conj D: sl_2-positivity of s_\u03bb[k_m] (m \u2265 4).',
            ],
            'Mapped Obstructions & 2026 Hierarchy Context',
            [
                '\u2022 L(4, 4) separates Harman et al. (2026) strong sl_2',
                '  (\u03c0 \u2265 0 via 6-chain SCD) from Thm 5 (\u03c0 > 0 NO).',
                '\u2022 Prime 349 in |det U^10| (3\u00d76); p \u2265 4 fibers bimodal.',
                '\u2022 0/6,144 state-paren on U_3; 0/698 GK on P_(3,6).',
                '\u2022 Deg-1 Laurent wall on 3\u00d76 needs deg \u2265 2 SOS.',
            ],
            'UNSETTLED (EXCLUDED FROM PROVED DENOMINATORS)',
            [
                '\u2022 Strict m, n \u2265 3 (mn even) / k \u2265 2 scope fence.',
                '\u2022 Width-2 strips (k = 1, fence posets; settled by',
                '  Kantarc\u0131 O\u011fuz\u2013Ravichandran 2023) excluded.',
                '\u2022 Explicitly unsettled: not counted in the 14 proved',
                '  main results. No human mathematician has refereed.',
            ],
        ),
    ]

    for y, h, fc, ec, tc, t1, l1, t2, l2, t3, l3 in rows:
        parts.append(svg_card(20, y, 382, h, t1, l1, fc, ec, tc))
        parts.append(svg_card(439, y, 382, h, t2, l2, fc, ec, tc))
        parts.append(svg_card(858, y, 382, h, t3, l3, fc, ec, tc))
        ymid = y + h // 2
        parts.append(svg_arrow(406, ymid, 435, ec))
        parts.append(svg_arrow(825, ymid, 854, ec))

    parts.append('</svg>')
    return '\n'.join(parts) + '\n'


def make_figure(out_png, out_txt):
    """Render Figure 1 at 300 DPI via rsvg-convert + Pillow pHYs metadata."""
    out_png.parent.mkdir(parents=True, exist_ok=True)
    svg_text = build_svg()
    subprocess.run(
        ['rsvg-convert', '-w', '3780', '-h', '2172', '-f', 'png', '-o',
         str(out_png)],
        input=svg_text.encode('utf-8'),
        check=True,
        capture_output=True,
    )
    with Image.open(out_png) as img:
        img.save(out_png, format='PNG', dpi=(300, 300))
        w_px, h_px = img.size

    receipt = '\n'.join([
        'Figure 1: discovery_architecture.png (Draft 4)',
        f'Resolution: 300 DPI ({w_px} x {h_px} px), 3 columns x 4 aligned rows, 0 crossing arrows',
        'Pure-Kernel Algebraic & Width-3 (Tracks 1-4): 12 main + 4 supporting + 26 partial + 17 structural = 59 compared declarations in DominoLefschetz v4.35.0 (510 verified decls, 304 Sanity)',
        'Written + Partial Lean (Tracks 2 & 5): Prop 7 (17 Lean sub-theorems) & Thm 14 (3 Lean sub-theorems) proved in Sec. 3; hermetic compute.py (0 floats)',
        'Empirical Frontiers (Tracks 3 & 4): Prop 9 (5 Lean sub-theorems, 28/28 boards to 3x16) & Prop 13 (1 Lean sub-theorem, 15/15 SCDs), zero-float compute.py',
        'Open Conjectures A-D: Conj 15 excluded from proved denominators; strict m,n >= 3 / k >= 2 scope fence.',
    ]) + '\n'
    out_txt.write_text(receipt, encoding='utf-8')


def build_parser():
    parser = argparse.ArgumentParser(description='Generate Draft 4 Figure 1.')
    parser.add_argument('-o', '--output',
                        default=str(pathlib.Path(__file__).with_name('discovery_architecture.png')),
                        help='Output PNG path.')
    parser.add_argument('-r', '--receipt',
                        default=str(pathlib.Path(__file__).with_name('discovery_architecture.out')),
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
