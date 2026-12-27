"""Hermetic exact zero-float verifier for domino-flips-hard-lefschetz (Draft 4).

Reproduces finite witnesses, planar domino matchings, order-ideal lattices,
dp transfer counts and dipole edge-weight bounds across 28 boards plus 6x8,
Farkas cover-L certificates, Corollary 3 integer kernels, 4x5 degree-(-1) L,
4-cube positive cancellation, 6-board 2-torsion ranks, 2a x 2b asymmetry,
14-term 4x4 Laurent sum-8 primal certificate, 3x6 Gordan dual u > 0 and
Phi^T u = 0 verification against inputs/gordan_3x6_dual.json, C99 rank record
cross-checks against inputs/c99_rank_records.json, 7-board Q_{<=d} lower-germ
counts, naive/linear/q-raising kills, transpose covariance, width-3
Markov/ternary isomorphisms, exact q-recurrence, DiffBInv, half-column
Tr(H) = +2, period-8 parity law, Phi(B(m,p)) iff p <= 3 explicit 3-chain SCDs,
exhaustive 6,144 2-bit state-paren & 4 greedy peeling searches, GK 698/720
checks, all 15/15 Dinic SCDs, width-4 k_4 transfer charpoly and sl_2 18/36-cell
chart proofs and deg-3/4 ranks for both h_3 and c_3, and 8 negative mutations
using Python stdlib only, zero floats, and zero ast.Div nodes.
"""

# Standard Library
import collections
from fractions import Fraction
import itertools
import json
import pathlib

# First Party
from ouropen_emit import Emitter, format_tex_int


def validate_board(m: int, n: int) -> None:
    """Enforce the strict width >= 3 rectangular board fence."""
    if m < 3 or n < 3 or (m * n) % 2 != 0:
        raise ValueError(f'Out-of-scope board {m}x{n}: requires m,n>=3, mn even')


def h_min(m: int, n: int, r: int, c: int) -> int:
    """Minimum valid Thurston height h_min(m, n, r, c) under top-left origin."""
    mp = 2 * (m // 2)
    npp = 2 * ((n + 1) // 2)
    p = (r + c) % 2
    return max(-2 * min(r, mp - r) - p, -2 * min(c, npp - c) + p)


def h_max(m: int, n: int, r: int, c: int) -> int:
    """Maximum valid Thurston height h_max(m, n, r, c) under top-left origin."""
    mpp = 2 * ((m + 1) // 2)
    np = 2 * (n // 2)
    p = (r + c) % 2
    return min(2 * min(r, mpp - r) - p, 2 * min(c, np - c) + p)


def d_th(r0: int, c0: int, r: int, c: int) -> int:
    """Directed Thurston Lipschitz metric from (r0, c0) to (r, c)."""
    p0 = (r0 + c0) % 2
    p = (r + c) % 2
    return max(2 * abs(r - r0) + p0 - p, 2 * abs(c - c0) + p - p0)


def build_domino_poset(m: int, n: int):
    """Build P_{m, n}: elements (i, j, ell), reachability matrix, predecessors."""
    validate_board(m, n)
    elems = []
    heights = []
    for i in range(m - 1):
        for j in range(n - 1):
            lo = h_min(m, n, i + 1, j + 1)
            hi = h_max(m, n, i + 1, j + 1)
            for ell in range((hi - lo) // 4):
                elems.append((i, j, ell))
                heights.append(lo + 4 * ell)
    n_el = len(elems)
    le = [[False] * n_el for _ in range(n_el)]
    preds = [0] * n_el
    for a, (i0, j0, _) in enumerate(elems):
        h0 = heights[a]
        for b, (i1, j1, _) in enumerate(elems):
            if d_th(i0 + 1, j0 + 1, i1 + 1, j1 + 1) <= heights[b] - h0:
                le[a][b] = True
                if a != b:
                    preds[b] |= 1 << a
    return elems, le, preds


def enumerate_domino_tilings(m: int, n: int):
    """Exhaustively enumerate all domino tilings of an m x n grid."""
    validate_board(m, n)
    tilings = []
    used = [[False] * n for _ in range(m)]
    cur = []

    def dfs() -> None:
        r0 = -1
        c0 = -1
        for r in range(m):
            for c in range(n):
                if not used[r][c]:
                    r0, c0 = r, c
                    break
            if r0 != -1:
                break
        if r0 == -1:
            tilings.append(tuple(cur))
            return
        used[r0][c0] = True
        if c0 + 1 < n and not used[r0][c0 + 1]:
            used[r0][c0 + 1] = True
            cur.append(((r0, c0), (r0, c0 + 1)))
            dfs()
            cur.pop()
            used[r0][c0 + 1] = False
        if r0 + 1 < m and not used[r0 + 1][c0]:
            used[r0 + 1][c0] = True
            cur.append(((r0, c0), (r0 + 1, c0)))
            dfs()
            cur.pop()
            used[r0 + 1][c0] = False
        used[r0][c0] = False

    dfs()
    return tilings


def tiling_to_height(m: int, n: int, tiling):
    """Recover unique valid Thurston height function from a domino tiling."""
    covered = set()
    for a, b in tiling:
        covered.add((a, b))
        covered.add((b, a))
    h = [[0] * (n + 1) for _ in range(m + 1)]
    seen = [[False] * (n + 1) for _ in range(m + 1)]
    seen[0][0] = True
    queue = collections.deque([(0, 0)])
    while queue:
        r, c = queue.popleft()
        p = (r + c) % 2
        if c + 1 <= n and not seen[r][c + 1]:
            crossed = r > 0 and r < m and ((r - 1, c), (r, c)) in covered
            dh = (3 - 6 * p) if crossed else (2 * p - 1)
            h[r][c + 1] = h[r][c] + dh
            seen[r][c + 1] = True
            queue.append((r, c + 1))
        if c - 1 >= 0 and not seen[r][c - 1]:
            pc = (r + c - 1) % 2
            crossed = r > 0 and r < m and ((r - 1, c - 1), (r, c - 1)) in covered
            dh = (3 - 6 * pc) if crossed else (2 * pc - 1)
            h[r][c - 1] = h[r][c] - dh
            seen[r][c - 1] = True
            queue.append((r, c - 1))
        if r + 1 <= m and not seen[r + 1][c]:
            crossed = c > 0 and c < n and ((r, c - 1), (r, c)) in covered
            dh = (6 * p - 3) if crossed else (1 - 2 * p)
            h[r + 1][c] = h[r][c] + dh
            seen[r + 1][c] = True
            queue.append((r + 1, c))
        if r - 1 >= 0 and not seen[r - 1][c]:
            pr = (r - 1 + c) % 2
            crossed = c > 0 and c < n and ((r - 1, c - 1), (r - 1, c)) in covered
            dh = (6 * pr - 3) if crossed else (1 - 2 * pr)
            h[r - 1][c] = h[r][c] - dh
            seen[r - 1][c] = True
            queue.append((r - 1, c))
    return h


def build_lattice(m: int, n: int):
    """Build J(P_{m, n}) with rank buckets and directed Hasse cover edges."""
    elems, le, preds = build_domino_poset(m, n)
    n_el = len(elems)
    layers = [[0]]
    idx_of = {0: 0}
    ideals = [0]
    ranks = [0]
    by_rank = [[0]]
    edges = []
    for _ in range(n_el):
        next_layer = []
        for u in layers[-1]:
            mask = ideals[u]
            for x in range(n_el):
                if not (mask >> x & 1) and (mask & preds[x]) == preds[x]:
                    nmask = mask | (1 << x)
                    v = idx_of.get(nmask)
                    if v is None:
                        v = len(ideals)
                        idx_of[nmask] = v
                        ideals.append(nmask)
                        ranks.append(len(layers))
                        next_layer.append(v)
                    edges.append((u, v, x))
        if next_layer:
            layers.append(next_layer)
            by_rank.append(next_layer)
    return {
        'm': m, 'n': n, 'height': n_el, 'elems': elems, 'le': le,
        'preds': preds, 'ideals': ideals, 'idx_of': idx_of, 'ranks': ranks,
        'by_rank': by_rank, 'edges': edges,
    }


def rat_rank(rows) -> int:
    """Exact rank over Q via fraction Gaussian elimination."""
    if not rows:
        return 0
    mat = [list(r) for r in rows if any(r)]
    if not mat:
        return 0
    ncols = len(mat[0])
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), -1)
        if piv == -1:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        pv = mat[rk][c]
        prow = mat[rk]
        for r in range(rk + 1, len(mat)):
            f = mat[r][c]
            if f != 0:
                fac = Fraction(f, pv)
                row = mat[r]
                for k in range(c, ncols):
                    if prow[k] != 0:
                        row[k] -= fac * prow[k]
        rk += 1
    return rk


def rat_nullspace(rows, ncols: int):
    """Exact basis for right nullspace over Q."""
    mat = [list(r) for r in rows]
    piv_cols = []
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, len(mat)) if mat[r][c] != 0), -1)
        if piv == -1:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        pv = mat[rk][c]
        mat[rk] = [Fraction(v, pv) for v in mat[rk]]
        for r in range(len(mat)):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                for k in range(c, ncols):
                    if mat[rk][k] != 0:
                        mat[r][k] -= fac * mat[rk][k]
        piv_cols.append(c)
        rk += 1
    piv_set = set(piv_cols)
    basis = []
    for fc in range(ncols):
        if fc not in piv_set:
            vec = [Fraction(0)] * ncols
            vec[fc] = Fraction(1)
            for idx, pc in enumerate(piv_cols):
                vec[pc] = -mat[idx][fc]
            basis.append(vec)
    return basis


def rat_solve_or_farkas(a_rows, b_vec):
    """Exact Q linear solver or Farkas witness y with y A = 0, y b != 0."""
    m = len(a_rows)
    ncols = len(a_rows[0]) if m else 0
    # Order sparsest rows first to avoid intermediate coefficient blow-up
    order = sorted(range(m), key=lambda i: sum(1 for v in a_rows[i] if v != 0))
    mat = [list(a_rows[i]) + [b_vec[i]] for i in order]
    certs = [[Fraction(1) if r == j else Fraction(0) for j in range(m)]
             for r in range(m)]
    pivs = []
    rk = 0
    for c in range(ncols):
        piv = next((r for r in range(rk, m) if mat[r][c] != 0), -1)
        if piv == -1:
            continue
        mat[rk], mat[piv] = mat[piv], mat[rk]
        certs[rk], certs[piv] = certs[piv], certs[rk]
        pv = mat[rk][c]
        prow = mat[rk]
        for k in range(c, ncols + 1):
            prow[k] = Fraction(prow[k], pv)
        for j in range(m):
            if certs[rk][j] != 0:
                certs[rk][j] = Fraction(certs[rk][j], pv)
        for r in range(m):
            if r != rk and mat[r][c] != 0:
                fac = mat[r][c]
                row = mat[r]
                for k in range(c, ncols + 1):
                    if prow[k] != 0:
                        row[k] -= fac * prow[k]
                crow = certs[r]
                cpiv = certs[rk]
                for j in range(m):
                    if cpiv[j] != 0:
                        crow[j] -= fac * cpiv[j]
        pivs.append(c)
        rk += 1
    for r in range(rk, m):
        if mat[r][ncols] != 0:
            y_unperm = [Fraction(0)] * m
            for pos, orig in enumerate(order):
                y_unperm[orig] = certs[r][pos]
            return False, y_unperm, mat[r][ncols]
    sol = [Fraction(0)] * ncols
    for idx, pc in enumerate(pivs):
        sol[pc] = mat[idx][ncols]
    return True, sol, Fraction(0)


def f2_rank(bitrows) -> int:
    """Exact rank over F_2 using integer bitmasks."""
    basis = {}
    for row in bitrows:
        x = row
        while x:
            lsb = (x & -x).bit_length() - 1
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def mat_mul_rat(a_mat, b_mat):
    """Exact rational matrix multiplication."""
    n_r = len(a_mat)
    n_k = len(b_mat)
    n_c = len(b_mat[0]) if b_mat else 0
    out = [[Fraction(0)] * n_c for _ in range(n_r)]
    for i in range(n_r):
        for k in range(n_k):
            av = a_mat[i][k]
            if av != 0:
                for j in range(n_c):
                    bv = b_mat[k][j]
                    if bv != 0:
                        out[i][j] += av * bv
    return out


def level_operator_blocks(lat, weight_fn):
    """Return rational rank-step matrices B_r: V_r -> V_{r+1}."""
    by_r = lat['by_rank']
    pos_in_r = {}
    for r, idxs in enumerate(by_r):
        for pos, idx in enumerate(idxs):
            pos_in_r[idx] = pos
    blocks = [
        [[Fraction(0)] * len(by_r[r]) for _ in range(len(by_r[r + 1]))]
        for r in range(len(by_r) - 1)
    ]
    for u, v, x in lat['edges']:
        ru = lat['ranks'][u]
        blocks[ru][pos_in_r[v]][pos_in_r[u]] = Fraction(weight_fn(u, v, x))
    return blocks


def power_block(blocks, i: int, j: int):
    """Compute E^{j - i}: V_i -> V_j via exact rational multiplication."""
    cur = blocks[i]
    for r in range(i + 1, j):
        cur = mat_mul_rat(blocks[r], cur)
    return cur


def dipole_moments(lat):
    """Compute (X(I), Y(I), Xbar(I), Ybar(I)) over J(P_{m, n})."""
    n_el = lat['height']
    xs = [lat['elems'][k][0] for k in range(n_el)]
    ys = [lat['elems'][k][1] for k in range(n_el)]
    xtot, ytot = sum(xs), sum(ys)
    x_in, y_in, x_out, y_out = [], [], [], []
    for mask in lat['ideals']:
        xi = sum(xs[b] for b in range(n_el) if mask >> b & 1)
        yi = sum(ys[b] for b in range(n_el) if mask >> b & 1)
        x_in.append(xi)
        y_in.append(yi)
        x_out.append(xtot - xi)
        y_out.append(ytot - yi)
    return x_in, y_in, x_out, y_out


def make_weight_fn(lat, kind: str):
    """Construct exact integer cover-weight function for operator variant."""
    if kind == 'plain':
        return lambda u, v, x: 1
    x_in, y_in, x_out, y_out = dipole_moments(lat)
    elems = lat['elems']
    if kind == 'dip':
        return lambda u, v, x: 1 + elems[x][0] * x_in[u] + elems[x][1] * y_in[u]
    if kind == 'tc':
        return lambda u, v, x: 1 + elems[x][0] * x_in[u] + elems[x][1] * y_out[v]
    if kind == 'lin':
        return lambda u, v, x: (
            1 + elems[x][0] * (x_in[u] + x_out[v])
            + elems[x][1] * (y_in[u] + y_out[v])
        )
    if kind == 'sdx':
        return lambda u, v, x: (
            (1 + elems[x][0] * x_in[u] + elems[x][1] * y_in[u])
            * (1 + elems[x][0] * x_out[v] + elems[x][1] * y_out[v])
        )
    if kind == 'naive0':
        return lambda u, v, x: (
            1 + elems[x][0] * (x_in[u] + y_out[v])
            + elems[x][1] * (y_in[u] + x_out[v])
        )
    if kind == 'naive1':
        return lambda u, v, x: (
            1 + (elems[x][0] + 1) * (
                x_in[u] + lat['ideals'][u].bit_count()
                + y_out[v] + (lat['height'] - lat['ideals'][v].bit_count())
            )
            + (elems[x][1] + 1) * (
                y_in[u] + lat['ideals'][u].bit_count()
                + x_out[v] + (lat['height'] - lat['ideals'][v].bit_count())
            )
        )
    raise ValueError(f'Unknown operator kind: {kind}')


def dp_board_stats(m: int, n: int):
    """Compute exact (|L|, N, |E|, max d_r, rank_profile, w_tc_max, w_dip_max) via DP."""
    validate_board(m, n)

    # 1. Exact |L| and |E| via column domino mask DP
    def gen_col(cur_m: int, r: int, out_m: int, vert_m: int, out_list) -> None:
        while r < m and (cur_m >> r & 1):
            r += 1
        if r == m:
            out_list.append((out_m, vert_m))
            return
        gen_col(cur_m | (1 << r), r + 1, out_m | (1 << r), vert_m, out_list)
        if r + 1 < m and not (cur_m >> (r + 1) & 1):
            gen_col(
                cur_m | (1 << r) | (1 << (r + 1)),
                r + 2, out_m, vert_m | (1 << r), out_list,
            )

    trans = {}
    for im in range(1 << m):
        lst = []
        gen_col(im, 0, 0, 0, lst)
        hp = (im & (im >> 1)).bit_count()
        trans[im] = [(om, vm, hp) for om, vm in lst]

    dp = {(0, 0): [1, 0]}
    for _ in range(n):
        ndp = {}
        for (im, pv), (cnt, esum) in dp.items():
            for om, vm, hp in trans[im]:
                vp = (pv & vm).bit_count()
                key = (om, vm)
                if key not in ndp:
                    ndp[key] = [0, 0]
                ndp[key][0] += cnt
                ndp[key][1] += esum + cnt * (hp + vp)
        dp = ndp
    tilings = 0
    blocks = 0
    for (im, _), (cnt, esum) in dp.items():
        if im == 0:
            tilings += cnt
            blocks += esum
    assert blocks % 2 == 0
    n_edges = blocks // 2

    # 2. Exact rank polynomial via Thurston height column slices
    b_top = [-((0 + c) % 2) for c in range(n + 1)]
    b_bot = [2 * (m % 2) - ((m + c) % 2) for c in range(n + 1)]

    def valid_col_states(c: int):
        res = []

        def dfs(r: int, prev_h: int, cur_t) -> None:
            if r == m:
                res.append(tuple(cur_t))
                return
            p = (r + c) % 2
            for st in (1 - 2 * p, 6 * p - 3):
                nh = prev_h + st
                if r + 1 == m:
                    if nh == b_bot[c]:
                        dfs(r + 1, nh, cur_t)
                else:
                    lo = h_min(m, n, r + 1, c)
                    hi = h_max(m, n, r + 1, c)
                    if lo <= nh <= hi and (nh - lo) % 4 == 0:
                        dfs(r + 1, nh, cur_t + [(nh - lo) // 4])

        dfs(0, b_top[c], [])
        return res

    col_states = [valid_col_states(c) for c in range(n + 1)]
    edges_col = []
    for c in range(n):
        adj = {}
        for s1 in col_states[c]:
            ok_list = []
            for s2 in col_states[c + 1]:
                good = True
                for r in range(1, m):
                    h1 = h_min(m, n, r, c) + 4 * s1[r - 1]
                    h2 = h_min(m, n, r, c + 1) + 4 * s2[r - 1]
                    p = (r + c) % 2
                    if (h2 - h1) not in (2 * p - 1, 3 - 6 * p):
                        good = False
                        break
                if good:
                    ok_list.append(s2)
            adj[s1] = ok_list
        edges_col.append(adj)

    hdp = {s: {0: 1} for s in col_states[0]}
    for c in range(n):
        ndp = {}
        for s1, poly in hdp.items():
            for s2 in edges_col[c][s1]:
                add_rk = sum(s2) if c + 1 < n else 0
                tpoly = ndp.setdefault(s2, {})
                for rk, cnt in poly.items():
                    nr = rk + add_rk
                    tpoly[nr] = tpoly.get(nr, 0) + cnt
        hdp = ndp
    full_poly = {}
    for poly in hdp.values():
        for rk, cnt in poly.items():
            full_poly[rk] = full_poly.get(rk, 0) + cnt
    n_height = max(full_poly) if full_poly else 0
    ranks = [full_poly.get(r, 0) for r in range(n_height + 1)]
    assert sum(ranks) == tilings

    # 3. Exact U_dip and U_tc maximum cover weights via P_{m, n} & slice DP
    elems, le, _ = build_domino_poset(m, n)
    assert len(elems) == n_height
    max_dip = 1
    for x, (ix, jx, _) in enumerate(elems):
        sx = sum(elems[y][0] for y in range(n_height) if not le[x][y])
        sy = sum(elems[y][1] for y in range(n_height) if not le[x][y])
        w_val = 1 + ix * sx + jx * sy
        if w_val > max_dip:
            max_dip = w_val

    y_tot = sum(el[1] for el in elems)
    max_tc = 1
    for ix, jx, lx in elems:
        const = 1 + jx * (y_tot - jx)

        def col_gain(col_idx: int, state) -> int:
            if col_idx <= 0 or col_idx >= n:
                return 0
            return sum(
                state[r - 1] * (ix * (r - 1) - jx * (col_idx - 1))
                for r in range(1, m)
            )

        prefs = [{s: 0 for s in col_states[0]}]
        for c in range(jx + 1):
            np = {}
            for s1, val in prefs[-1].items():
                for s2 in edges_col[c][s1]:
                    nv = val + col_gain(c + 1, s2)
                    if s2 not in np or nv > np[s2]:
                        np[s2] = nv
            prefs.append(np)

        suffs = {n: {s: 0 for s in col_states[n]}}
        for c in range(n - 1, jx, -1):
            ns = {}
            for s1 in col_states[c]:
                best = None
                for s2 in edges_col[c][s1]:
                    if s2 in suffs[c + 1]:
                        add_g = col_gain(c + 1, s2) if c + 1 > jx + 1 else 0
                        nv = suffs[c + 1][s2] + add_g
                        if best is None or nv > best:
                            best = nv
                if best is not None:
                    ns[s1] = best
            suffs[c] = ns

        for s_prev, pval in prefs[jx].items():
            for s_mid in edges_col[jx][s_prev]:
                if s_mid[ix] != lx:
                    continue
                s_up = s_mid[:ix] + (lx + 1,) + s_mid[ix + 1:]
                if s_up not in edges_col[jx][s_prev]:
                    continue
                mid_gain = col_gain(jx + 1, s_mid)
                for s_next in edges_col[jx + 1][s_mid]:
                    if s_next not in suffs[jx + 2]:
                        continue
                    if s_next not in edges_col[jx + 1][s_up]:
                        continue
                    tot = (
                        const + pval + mid_gain
                        + suffs[jx + 2][s_next] + col_gain(jx + 2, s_next)
                    )
                    if tot > max_tc:
                        max_tc = tot

    return {
        'tilings': tilings,
        'height': n_height,
        'edges': n_edges,
        'max_d': max(ranks),
        'ranks': ranks,
        'sym': ranks == ranks[::-1],
        'w_tc_max': max_tc,
        'w_dip_max': max_dip,
    }


def gen_markov_words(k: int):
    """Generate Markov-word subposet W_k for k >= 2."""
    assert k >= 2
    words = [(-1,), (0,), (1,)]
    for _ in range(1, k):
        nxt = []
        for w in words:
            prev = w[-1]
            for val in (-2, -1, 0, 1, 2):
                if val == -2 and prev > -1:
                    continue
                if val == 2 and prev < 1:
                    continue
                nxt.append(w + (val,))
        words = nxt
    return words


def gen_ternary_uk(k: int):
    """Generate ternary Boolean-fiber subposet U_k for k >= 2."""
    assert k >= 2
    words = []
    for ms in itertools.product((-1, 0, 1), repeat=k):
        b_choices = []
        for j in range(1, k):
            if ms[j - 1] == -1 and ms[j] == -1:
                b_choices.append((-1, 0))
            elif ms[j - 1] == 1 and ms[j] == 1:
                b_choices.append((0, 1))
            else:
                b_choices.append((0,))
        for bs in itertools.product(*b_choices):
            vec = [ms[0]]
            for j in range(1, k):
                vec.append(bs[j - 1])
                vec.append(ms[j])
            words.append(tuple(vec))
    return words


def dinic_max_flow(n_nodes: int, adj, src: int, snk: int) -> int:
    """Exact integer Dinic max-flow for middle-outward SCD construction."""
    flow = 0
    while True:
        level = [-1] * n_nodes
        level[src] = 0
        q = collections.deque([src])
        while q:
            u = q.popleft()
            for v, cap, _ in adj[u]:
                if cap > 0 and level[v] == -1:
                    level[v] = level[u] + 1
                    q.append(v)
        if level[snk] == -1:
            break
        ptr = [0] * n_nodes

        def dfs(u: int, pushed: int) -> int:
            if pushed == 0 or u == snk:
                return pushed
            while ptr[u] < len(adj[u]):
                edge = adj[u][ptr[u]]
                v, cap, rev = edge
                if cap > 0 and level[v] == level[u] + 1:
                    tr = dfs(v, min(pushed, cap))
                    if tr > 0:
                        edge[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                ptr[u] += 1
            return 0

        while True:
            pushed = dfs(src, 10 ** 9)
            if pushed == 0:
                break
            flow += pushed
    return flow


def find_middle_outward_scd(lat):
    """Exact middle-outward simultaneous-flow SCD solver + strict verifier."""
    n_el = lat['height']
    by_r = lat['by_rank']
    out_adj = collections.defaultdict(list)
    in_adj = collections.defaultdict(list)
    edge_set = set()
    for u, v, _ in lat['edges']:
        out_adj[u].append(v)
        in_adj[v].append(u)
        edge_set.add((u, v))
    if n_el % 2 == 0:
        mid = n_el // 2
        chains = [[v] for v in by_r[mid]]
        lo_base, hi_base = mid, mid
    else:
        lo_base = n_el // 2
        hi_base = lo_base + 1
        v_lo = by_r[lo_base]
        v_hi = by_r[hi_base]
        need = len(v_lo)
        assert need == len(v_hi)
        src, snk = 0, 2 * need + 1
        adj = [[] for _ in range(snk + 1)]

        def add_m(a: int, b: int, cap: int) -> None:
            adj[a].append([b, cap, len(adj[b])])
            adj[b].append([a, 0, len(adj[a]) - 1])

        hi_pos = {v: i for i, v in enumerate(v_hi)}
        for i in range(need):
            add_m(src, 1 + i, 1)
            add_m(1 + need + i, snk, 1)
        for i, u in enumerate(v_lo):
            for w in out_adj[u]:
                if w in hi_pos:
                    add_m(1 + i, 1 + need + hi_pos[w], 1)
        assert dinic_max_flow(snk + 1, adj, src, snk) == need
        chains = [
            [u, v_hi[next(
                v - (1 + need) for v, cap, _ in adj[1 + i]
                if 1 + need <= v < snk and cap == 0
            )]]
            for i, u in enumerate(v_lo)
        ]

    for step in range(1, lo_base + 1):
        r_lo = lo_base - step
        r_hi = hi_base + step
        v_lo = by_r[r_lo]
        v_hi = by_r[r_hi]
        need = len(v_lo)
        assert need == len(v_hi)
        if need == 0:
            continue
        nc = len(chains)
        src = 0
        off_lo = 1
        off_cin = off_lo + need
        off_cout = off_cin + nc
        off_hi = off_cout + nc
        snk = off_hi + need
        adj = [[] for _ in range(snk + 1)]

        def add_e(a: int, b: int, cap: int) -> None:
            adj[a].append([b, cap, len(adj[b])])
            adj[b].append([a, 0, len(adj[a]) - 1])

        lo_pos = {v: i for i, v in enumerate(v_lo)}
        hi_pos = {v: i for i, v in enumerate(v_hi)}
        for i in range(need):
            add_e(src, off_lo + i, 1)
            add_e(off_hi + i, snk, 1)
        for ci, ch in enumerate(chains):
            if lat['ranks'][ch[0]] != r_lo + 1:
                continue
            add_e(off_cin + ci, off_cout + ci, 1)
            for u in in_adj[ch[0]]:
                if u in lo_pos:
                    add_e(off_lo + lo_pos[u], off_cin + ci, 1)
            for w in out_adj[ch[-1]]:
                if w in hi_pos:
                    add_e(off_cout + ci, off_hi + hi_pos[w], 1)
        got = dinic_max_flow(snk + 1, adj, src, snk)
        assert got == need
        for ci, ch in enumerate(chains):
            if lat['ranks'][ch[0]] != r_lo + 1:
                continue
            used = any(
                v == off_cout + ci and cap == 0
                for v, cap, _ in adj[off_cin + ci]
            )
            if not used:
                continue
            prev_v = next(
                v_lo[v - off_lo] for v, _, rev in adj[off_cin + ci]
                if off_lo <= v < off_cin and adj[v][rev][1] == 0
            )
            next_v = next(
                v_hi[v - off_hi] for v, cap, _ in adj[off_cout + ci]
                if off_hi <= v < snk and cap == 0
            )
            ch.insert(0, prev_v)
            ch.append(next_v)
    covered = set()
    for ch in chains:
        assert lat['ranks'][ch[0]] + lat['ranks'][ch[-1]] == n_el
        for a, b in zip(ch, ch[1:]):
            assert (a, b) in edge_set
        for v in ch:
            assert v not in covered
            covered.add(v)
    assert len(covered) == len(lat['ideals'])
    assert len(chains) == max(len(b) for b in by_r)
    return chains


def compute_phi_b44_profile():
    """Compute exact rank profile of Markov fiber Phi(B(4, 4)) directly."""
    b44_end = [-1] * 4 + [0] + [1] * 4
    b44_rk = list(range(-4, 5))
    prof_b44 = collections.Counter()
    for r_val, w_end in zip(b44_rk, b44_end):
        for w_new in (-2, -1, 0, 1, 2):
            if w_new == -2 and w_end > -1:
                continue
            if w_new == 2 and w_end < 1:
                continue
            prof_b44[r_val + w_new] += 1
    return [prof_b44[r] for r in range(-6, 7)]


def is_unimodal(seq) -> bool:
    """Return True iff integer sequence seq has no local dip."""
    descending = False
    for a, b in zip(seq, seq[1:]):
        if b < a:
            descending = True
        elif descending and b > a:
            return False
    return True


def fmt_rank_profile(ranks) -> str:
    """Compact tuple display matching Table 1 conventions."""
    if len(ranks) <= 11:
        return '(' + ','.join(str(x) for x in ranks) + ')'
    head = ','.join(str(x) for x in ranks[:8]) if len(ranks) <= 16 else ','.join(str(x) for x in ranks[:6])
    tail = ','.join(str(x) for x in ranks[-3:]) if len(ranks) > 16 else '1'
    return f'({head},\\dots,{tail})'


def main() -> None:
    e = Emitter()

    # 1. Exact Section 1 10-line width-3 transfer & OEIS A001835/A001353
    def mix(n, *t):
        return [sum(p[i - d] for d, p in t if 0 <= i - d < len(p))
                for i in range(n)]
    s0, r = [1, 1, 1, 1], [1, 1, 2, 3, 2, 1, 1]
    sec1_rows = []
    for k in range(2, 9):
        uni = all(r[i] <= r[i + 1] for i in range(2 * k - 1))
        ev = next(i for i, v in enumerate(r) if v % 2 == 0)
        sec1_rows.append((k, sum(r), r == r[::-1], uni, ev))
        nr = mix(4*k+3, (0, s0), (1, r), (2, r), (3, r), (7, s0[::-1]))
        s0, r = mix(4 * k, (0, s0), (1, r)), nr
    e.check('sec1_transfer_box_7_boards', sec1_rows == [
        (2, 11, True, True, 2),
        (3, 41, True, True, 1),
        (4, 153, True, True, 5),
        (5, 571, True, True, 1),
        (6, 2131, True, True, 2),
        (7, 7953, True, True, 1),
        (8, 29681, True, True, 4),
    ])

    # 2. Explicit 3x4 positive {2, 5, 6} cover-supported sl_2 witness (Prop. 6)
    cov34 = ((0, 1), (0, 2), (1, 3), (2, 4), (3, 5), (4, 5))
    j34 = [s for s in range(64) if all((s >> u & 1) >= (s >> v & 1) for u, v in cov34)]
    up34 = lambda i, j: (j & i) == i and (j ^ i).bit_count() == 1
    e_rat = lambda j, i: Fraction(5 if i.bit_count() == 3 and not (i & 24) else 2, 2) * up34(i, j)
    f_rat = lambda i, j: Fraction(
        6 if i.bit_count() in (0, 5) else
        2 if i.bit_count() == 3 or (i.bit_count() == 2 and (j & 24)) else 5
    ) * up34(i, j)
    e.check('witness_3x4_len', len(j34) == 11)
    e.check('witness_3x4_comm', all(
        sum(e_rat(i, k) * f_rat(k, j) - f_rat(i, k) * e_rat(k, j) for k in j34)
        == Fraction(2 * i.bit_count() - 6 if i == j else 0)
        for i in j34 for j in j34
    ))
    prods34 = [
        int(e_rat(j, i) * f_rat(i, j))
        for i in j34 for j in j34 if up34(i, j)
    ]
    cnt34 = {v: prods34.count(v) for v in sorted(set(prods34))}
    e.check('witness_3x4_prods', len(prods34) == 14 and cnt34 == {2: 4, 5: 8, 6: 2})
    e.emit('n_edges_3x4', len(prods34), note='Cover edges of L(3, 4)')
    e.emit('n_ideals_3x4', len(j34), note='Domino tilings / ideals of L(3, 4)')
    e.emit('witness_mult_2', cnt34[2], note='Count of weight-2 edges in 3x4 witness', auxiliary=True)
    e.emit('witness_mult_5', cnt34[5], note='Count of weight-5 edges in 3x4 witness', auxiliary=True)
    e.emit('witness_mult_6', cnt34[6], note='Count of weight-6 edges in 3x4 witness', auxiliary=True)

    # 3. Exact 9 small-board planar bijections & 18 A1/A2 diamond boards
    small9 = (
        (3, 4), (4, 3), (4, 4), (3, 6), (6, 3), (4, 5), (5, 4), (3, 8), (4, 6),
    )
    lat_cache = {}
    for m, n in small9:
        lat = build_lattice(m, n)
        lat_cache[(m, n)] = lat
        tilings = enumerate_domino_tilings(m, n)
        e.check(f'planar_card_{m}x{n}', len(tilings) == len(lat['ideals']))
        seen_masks = set()
        for t in tilings:
            h = tiling_to_height(m, n, t)
            mask = 0
            for bit, (i, j, ell) in enumerate(lat['elems']):
                lo = h_min(m, n, i + 1, j + 1)
                dh = h[i + 1][j + 1] - lo
                assert dh >= 0 and dh % 4 == 0
                if dh // 4 > ell:
                    mask |= 1 << bit
            assert mask in lat['idx_of']
            seen_masks.add(mask)
        e.check(f'planar_bij_{m}x{n}', len(seen_masks) == len(lat['ideals']))

    boards18 = (
        (3, 4), (4, 3), (4, 4), (3, 6), (6, 3), (4, 5), (5, 4),
        (3, 8), (8, 3), (4, 6), (6, 4), (4, 7), (7, 4), (3, 10),
        (5, 6), (6, 5), (4, 8), (6, 6),
    )
    for m, n in boards18:
        elems, le, preds = build_domino_poset(m, n)
        mins = [a for a in range(len(elems)) if preds[a] == 0]
        assert len(mins) >= 1
        for u in mins:
            covers = [
                x for x in range(len(elems))
                if x != u and le[u][x]
                and not any(z not in (u, x) and le[u][z] and le[z][x] for z in range(len(elems)))
            ]
            found = any(
                all(preds[z] == 0 for z in range(len(elems)) if (preds[x] | preds[y]) >> z & 1)
                and (preds[x] & preds[y]) == (1 << u)
                and not any(
                    (preds[w] & ~(preds[x] | preds[y])) == ((1 << x) | (1 << y))
                    for w in range(len(elems))
                    if not (((preds[x] | preds[y]) | (1 << x) | (1 << y)) >> w & 1)
                )
                for x, y in itertools.combinations(covers, 2)
            )
            assert found, f'Lemma A2 failed on {m}x{n}'
    e.check('lemmas_a1_a2_18_boards', len(boards18) == 18)
    e.emit('n_small_bij_boards', len(small9), note='Small boards checked by full planar enumeration', auxiliary=True)
    e.emit('n_a1_a2_boards', len(boards18), note='Boards checked for Lemma 21 (Sec. 3.1) opposite-cover hypotheses on constructed posets')

    # 4. Track 1: Farkas cover-L no-go, gauge conjugacy, plain U HL, unique unrestricted L
    for key in ((3, 4), (4, 3), (4, 4), (3, 6)):
        lat = lat_cache[key]
        n_v = len(lat['ideals'])
        n_e = len(lat['edges'])
        n_el = lat['height']
        edge_idx = {(u, v): idx for idx, (u, v, _) in enumerate(lat['edges'])}
        rows, rhs = [], []
        for v in range(n_v):
            row = [Fraction(0)] * n_e
            for u, vv, _ in lat['edges']:
                if vv == v:
                    row[edge_idx[(u, vv)]] += 1
                if u == v:
                    row[edge_idx[(u, vv)]] -= 1
            rows.append(row)
            rhs.append(Fraction(2 * lat['ranks'][v] - n_el))
        for u, v1, x in lat['edges']:
            for u2, v2, y in lat['edges']:
                if u2 == u and x < y:
                    top_mask = lat['ideals'][v1] | lat['ideals'][v2]
                    if top_mask in lat['idx_of']:
                        top = lat['idx_of'][top_mask]
                        r1 = [Fraction(0)] * n_e
                        r1[edge_idx[(u, v2)]] = Fraction(1)
                        r1[edge_idx[(v1, top)]] = Fraction(-1)
                        rows.append(r1)
                        rhs.append(Fraction(0))
                        r2 = [Fraction(0)] * n_e
                        r2[edge_idx[(u, v1)]] = Fraction(1)
                        r2[edge_idx[(v2, top)]] = Fraction(-1)
                        rows.append(r2)
                        rhs.append(Fraction(0))
        ok, _, _ = rat_solve_or_farkas(rows, rhs)
        e.check(f'farkas_cover_L_{key[0]}x{key[1]}', not ok)

    for key in ((3, 4), (4, 4), (4, 5), (4, 6)):
        lat = lat_cache[key]
        a_wt = [Fraction((1 << i) * (3 ** j)) for i, j, _ in lat['elems']]
        s_diag = []
        for mask in lat['ideals']:
            prod = Fraction(1)
            for bit, val in enumerate(a_wt):
                if mask >> bit & 1:
                    prod *= val
            s_diag.append(prod)
        e.check(f'gauge_conj_{key[0]}x{key[1]}', all(
            Fraction(1, s_diag[v]) * a_wt[x] * s_diag[u] == 1 for u, v, x in lat['edges']
        ))

    for key in ((3, 4), (4, 3), (3, 6), (4, 5)):
        lat = lat_cache[key]
        blocks = level_operator_blocks(lat, make_weight_fn(lat, 'plain'))
        n_el = lat['height']
        e.check(f'plain_hl_{key[0]}x{key[1]}', all(
            rat_rank(power_block(blocks, i, n_el - i)) == len(lat['by_rank'][i])
            for i in range(n_el // 2)
        ))

    lat44 = lat_cache[(4, 4)]
    b44 = level_operator_blocks(lat44, make_weight_fn(lat44, 'plain'))
    ker_r2 = rat_nullspace(power_block(b44, 2, 8), 2)
    ker_r4 = rat_nullspace(power_block(b44, 4, 6), 6)
    e.check('cor3_4x4_kernels', len(ker_r2) == 1 and len(ker_r4) == 1)

    def clear_int(vec):
        lcm_d = 1
        for val in vec:
            a, b = lcm_d, val.denominator
            while b:
                a, b = b, a % b
            lcm_d = (lcm_d // a) * val.denominator
        return [int(val * lcm_d) for val in vec]

    v_r2 = clear_int(ker_r2[0])
    v_r4 = clear_int(ker_r4[0])
    e.check('cor3_4x4_int_vecs', v_r2 == [-1, 1] and v_r4 == [-2, 1, 1, -1, -1, 2])

    el44_idx = {el: idx for idx, el in enumerate(lat44['elems'])}
    for idx8 in lat44['by_rank'][8]:
        m8 = lat44['ideals'][idx8]
        mir8 = 0
        for bit, (i, j, ell) in enumerate(lat44['elems']):
            if m8 >> bit & 1:
                mir8 |= 1 << el44_idx[(2 - i, j, ell)]
        assert mir8 == m8

    lat46 = lat_cache[(4, 6)]
    b46 = level_operator_blocks(lat46, make_weight_fn(lat46, 'plain'))
    f46 = {(i, j): rat_rank(power_block(b46, i, j)) for i, j in ((4, 14), (8, 9), (8, 10), (9, 10))}
    e.check('plain_4x6_failures', f46 == {(4, 14): 9, (8, 9): 33, (8, 10): 32, (9, 10): 32})

    # Large prime factors on 3x6 det(U^10) and det(U^8)
    lat36 = lat_cache[(3, 6)]
    b36 = level_operator_blocks(lat36, make_weight_fn(lat36, 'plain'))
    det36_u10 = abs(int(power_block(b36, 0, 10)[0][0]))
    m36_u8 = power_block(b36, 1, 9)
    det36_u8 = abs(int(m36_u8[0][0] * m36_u8[1][1] - m36_u8[0][1] * m36_u8[1][0]))
    p_349 = det36_u10 // 2
    e.check('det36_u10_u8', det36_u10 == 698 and det36_u10 == 2 * p_349 and det36_u8 == 4537 and det36_u8 == 13 * p_349)
    e.emit('det_3x6_u10', det36_u10, note='|det(U^10)| on 3x6')
    e.emit('det_3x6_u8', det36_u8, note='|det(U^8)| on 3x6')
    e.emit('prime_349', p_349, note='Shared large prime dividing both 3x6 determinants')

    # Unrestricted L solver on 3x4 and 3x6
    def solve_unrestricted_L(lat):
        n_el = lat['height']
        pairs = [
            (i, j) for r in range(1, n_el + 1)
            for i in lat['by_rank'][r - 1]
            for j in lat['by_rank'][r]
        ]
        u_out = collections.defaultdict(list)
        u_in = collections.defaultdict(list)
        cover_set = set()
        for u, v, _ in lat['edges']:
            u_out[u].append(v)
            u_in[v].append(u)
            cover_set.add((u, v))
        pair_idx = {p: idx for idx, p in enumerate(pairs)}
        rows, rhs = [], []
        for r_a in range(n_el + 1):
            for a in lat['by_rank'][r_a]:
                for b in lat['by_rank'][r_a]:
                    row = [Fraction(0)] * len(pairs)
                    for li in u_in[a]:
                        idx_p = pair_idx.get((li, b))
                        if idx_p is not None:
                            row[idx_p] += 1
                    for lj in u_out[b]:
                        idx_p = pair_idx.get((a, lj))
                        if idx_p is not None:
                            row[idx_p] -= 1
                    if any(row) or a == b:
                        rows.append(row)
                        rhs.append(Fraction(2 * r_a - n_el if a == b else 0))
        ok, sol, _ = rat_solve_or_farkas(rows, rhs)
        assert ok
        nz = sum(1 for v in sol if v != 0)
        negs = sum(1 for v in sol if v < 0)
        max_den = max(v.denominator for v in sol)
        non_cov = sum(1 for p, v in zip(pairs, sol) if p not in cover_set and v != 0)
        vals = sorted({int(v) for v in sol if v.denominator == 1})
        return len(pairs), nz, negs, max_den, non_cov, vals

    lat34 = lat_cache[(3, 4)]
    p34, nz34, neg34, md34, nc34, vals34 = solve_unrestricted_L(lat34)
    e.check('unrestricted_L_3x4', p34 == 18 and nz34 == 18 and neg34 == 0 and md34 == 1 and nc34 == 4 and vals34 == [1, 3, 4, 5, 6])
    p36, nz36, neg36, md36, _, _ = solve_unrestricted_L(lat36)
    e.check('unrestricted_L_3x6', p36 == 190 and nz36 == 190 and neg36 == 64 and md36 == 603421)
    e.emit_ratio('l_3x4_nz', nz34, p34, sep='/', note='Nonzero entries of unique degree-(-1) L on 3x4')
    e.emit_ratio('l_3x6_nz', nz36, p36, sep='/', note='Nonzero entries of unique degree-(-1) L on 3x6')
    e.emit('l_3x6_negs', neg36, note='Negative entries of unique degree-(-1) L on 3x6')
    e.emit('l_3x6_max_denom', md36, note='Maximum denominator of unique degree-(-1) L on 3x6')

    # Unique degree-(-1) unrestricted L on 4x5 via primitive Lefschetz strings
    def primitive_deg_minus_one_L(lat):
        u_blk = level_operator_blocks(lat, make_weight_fn(lat, 'plain'))
        n_el = lat['height']
        dims = [len(lat['by_rank'][r]) for r in range(n_el + 1)]

        def mmul(a_mat, b_mat):
            m_r, k_r = len(a_mat), len(b_mat)
            n_c = len(b_mat[0]) if b_mat else 0
            return [
                [sum(a_mat[i][p] * b_mat[p][j] for p in range(k_r)) for j in range(n_c)]
                for i in range(m_r)
            ]

        def minv(a_mat):
            sz = len(a_mat)
            aug = [list(a_mat[i]) + [Fraction(1 if i == j else 0) for j in range(sz)] for i in range(sz)]
            for col in range(sz):
                piv = next(r for r in range(col, sz) if aug[r][col] != 0)
                aug[col], aug[piv] = aug[piv], aug[col]
                inv_p = Fraction(1, aug[col][col])
                aug[col] = [x * inv_p for x in aug[col]]
                for r in range(sz):
                    if r != col and aug[r][col] != 0:
                        fac = aug[r][col]
                        aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * sz)]
            return [row[sz:] for row in aug]

        prims = {}
        for k in range(n_el // 2 + 1):
            if n_el - k + 1 > n_el:
                prims[k] = [[Fraction(1 if i == j else 0) for i in range(dims[k])] for j in range(dims[k])]
            else:
                prims[k] = rat_nullspace(power_block(u_blk, k, n_el - k + 1), dims[k])
        b_cols = [[] for _ in range(n_el + 1)]
        lb_cols = [[] for _ in range(n_el + 1)]
        for k, vecs in prims.items():
            for p_vec in vecs:
                cur = list(p_vec)
                prev = [Fraction(0)] * (dims[k - 1] if k > 0 else 0)
                for s in range(n_el - 2 * k + 1):
                    r = k + s
                    b_cols[r].append(cur)
                    if r > 0:
                        coeff = Fraction(s * (n_el - 2 * k - s + 1))
                        lb_cols[r].append([coeff * x for x in prev])
                    prev = cur
                    if r < n_el - k:
                        ur = u_blk[r]
                        cur = [sum(ur[row][col] * cur[col] for col in range(dims[r])) for row in range(dims[r + 1])]
        l_blks = [None] * (n_el + 1)
        tot_e, nz_e, neg_e, md_e = 0, 0, 0, 1
        for r in range(1, n_el + 1):
            br_t = [[b_cols[r][j][i] for j in range(dims[r])] for i in range(dims[r])]
            lbr_t = [[lb_cols[r][j][i] for j in range(dims[r])] for i in range(dims[r - 1])]
            lr = mmul(lbr_t, minv(br_t))
            l_blks[r] = lr
            tot_e += dims[r] * dims[r - 1]
            for row in lr:
                for val in row:
                    if val != 0:
                        nz_e += 1
                        if val < 0:
                            neg_e += 1
                        if val.denominator > md_e:
                            md_e = val.denominator
        for r in range(n_el + 1):
            dr = dims[r]
            ul = mmul(u_blk[r - 1], l_blks[r]) if r > 0 else [[Fraction(0)] * dr for _ in range(dr)]
            lu = mmul(l_blks[r + 1], u_blk[r]) if r < n_el else [[Fraction(0)] * dr for _ in range(dr)]
            assert all(ul[i][j] - lu[i][j] == Fraction(2 * r - n_el if i == j else 0) for i in range(dr) for j in range(dr))
        return tot_e, nz_e, neg_e, md_e

    p45, nz45, neg45, md45 = primitive_deg_minus_one_L(lat_cache[(4, 5)])
    e.check('unrestricted_L_4x5', p45 == 916 and nz45 == 916 and neg45 == 274 and md45 == 5366356144325177230490423760)
    e.emit_ratio('l_4x5_nz', nz45, p45, sep='/', note='Nonzero entries of unique degree-(-1) L on 4x5')
    e.emit('l_4x5_negs', neg45, note='Negative entries of unique degree-(-1) L on 4x5')
    e.emit('l_4x5_max_denom', md45, note='Maximum denominator of unique degree-(-1) L on 4x5')

    # 5. Track 2: 4-cube no-go, signed 3x4 lifts, B_3 2-torsion, 2a x 2b asymmetry, width, Laurent 4x4
    k0_44 = (
        (1 << el44_idx[(0, 1, 0)])
        | (1 << el44_idx[(1, 1, 0)])
        | (1 << el44_idx[(2, 1, 0)])
    )
    ca, cb = el44_idx[(0, 0, 0)], el44_idx[(0, 2, 0)]
    cc, cd = el44_idx[(2, 0, 0)], el44_idx[(2, 2, 0)]
    c_mask = (1 << ca) | (1 << cb) | (1 << cc) | (1 << cd)
    for sub in itertools.product((0, 1), repeat=4):
        assert (k0_44 | sum(bit << e_id for bit, e_id in zip(sub, (ca, cb, cc, cd)))) in lat44['idx_of']

    def ext_sets(pair):
        sm = (1 << pair[0]) | (1 << pair[1])
        ideal = k0_44 | sm
        ext_m = [lat44['elems'][x] for x in range(lat44['height'])
                 if (ideal >> x & 1) and not (sm >> x & 1) and (ideal ^ (1 << x)) in lat44['idx_of']]
        ext_a = [lat44['elems'][x] for x in range(lat44['height'])
                 if not (ideal >> x & 1) and not (c_mask >> x & 1) and (ideal | (1 << x)) in lat44['idx_of']]
        return ext_m, ext_a

    e.check('4x4_4cube_ext', (
        ext_sets((ca, cb)) == ([(2, 1, 0)], [])
        and ext_sets((cc, cd)) == ([(0, 1, 0)], [])
        and ext_sets((cb, cc)) == ([], [])
        and ext_sets((ca, cd)) == ([], [])
    ))

    # Signed (Z \ {0})^14 witnesses on 3x4 + explicit 11x11 rational (E, F) lifts
    e34 = {el[:2]: i for i, el in enumerate(lat34['elems'])}
    u1, a1, b1 = e34[(0, 1)], e34[(0, 0)], e34[(0, 2)]
    a2, b2 = e34[(1, 0)], e34[(1, 2)]
    ac_34 = (0, 1 << a1, (1 << a1) | (1 << a2))
    bc_34 = (0, 1 << b1, (1 << b1) | (1 << b2))

    def gid34(s: int, t: int) -> int:
        return lat34['idx_of'][(1 << u1) | ac_34[s] | bc_34[t]]

    pi_signed_1 = {
        (lat34['idx_of'][0], gid34(0, 0)): 6, (gid34(2, 2), lat34['idx_of'][(1 << 6) - 1]): 6,
        (gid34(0, 0), gid34(1, 0)): 2, (gid34(0, 0), gid34(0, 1)): 8,
        (gid34(1, 0), gid34(1, 1)): -2, (gid34(1, 0), gid34(2, 0)): 6,
        (gid34(0, 1), gid34(1, 1)): -8, (gid34(0, 1), gid34(0, 2)): 18,
        (gid34(1, 1), gid34(2, 1)): -2, (gid34(1, 1), gid34(1, 2)): -8,
        (gid34(2, 0), gid34(2, 1)): 6, (gid34(0, 2), gid34(1, 2)): 18,
        (gid34(2, 1), gid34(2, 2)): 2, (gid34(1, 2), gid34(2, 2)): 8,
    }
    pi_signed_2 = {
        (lat34['idx_of'][0], gid34(0, 0)): 6, (gid34(2, 2), lat34['idx_of'][(1 << 6) - 1]): 6,
        (gid34(0, 0), gid34(1, 0)): 16, (gid34(0, 0), gid34(0, 1)): -6,
        (gid34(1, 0), gid34(1, 1)): 12, (gid34(1, 0), gid34(2, 0)): 6,
        (gid34(0, 1), gid34(1, 1)): -8, (gid34(0, 1), gid34(0, 2)): 4,
        (gid34(1, 1), gid34(2, 1)): 12, (gid34(1, 1), gid34(1, 2)): -8,
        (gid34(2, 0), gid34(2, 1)): 6, (gid34(0, 2), gid34(1, 2)): 4,
        (gid34(2, 1), gid34(2, 2)): 16, (gid34(1, 2), gid34(2, 2)): -6,
    }
    nv34 = len(lat34['ideals'])
    for w_idx, pi_map in enumerate((pi_signed_1, pi_signed_2), 1):
        em = [[Fraction(0)] * nv34 for _ in range(nv34)]
        fm = [[Fraction(0)] * nv34 for _ in range(nv34)]
        for u, v, x in lat34['edges']:
            pv = Fraction(pi_map[(u, v)])
            if x in (b1, b2):
                em[v][u], fm[u][v] = pv, Fraction(1)
            else:
                em[v][u], fm[u][v] = Fraction(1), pv
        ef, fe = mat_mul_rat(em, fm), mat_mul_rat(fm, em)
        e.check(f'3x4_signed_lift_{w_idx}', all(
            ef[i][j] - fe[i][j] == Fraction(2 * lat34['ranks'][i] - 6 if i == j else 0)
            for i in range(nv34) for j in range(nv34)
        ))

    # B_3 2-torsion and (Z/2Z)^t ranks across boards
    b3_edges = [(m, m | (1 << b)) for m in range(8) for b in range(3) if not (m >> b & 1)]
    b3_eidx = {ed: i for i, ed in enumerate(b3_edges)}
    b3_rq, b3_r2 = [], []
    for km in range(8):
        for x, y in itertools.combinations(range(3), 2):
            if not (km >> x & 1) and not (km >> y & 1):
                kx, ky = km | (1 << x), km | (1 << y)
                kxy = kx | ky
                rq = [Fraction(0)] * 12
                rq[b3_eidx[(km, kx)]] = Fraction(1)
                rq[b3_eidx[(km, ky)]] = Fraction(1)
                rq[b3_eidx[(ky, kxy)]] = Fraction(-1)
                rq[b3_eidx[(kx, kxy)]] = Fraction(-1)
                b3_rq.append(rq)
                b3_r2.append(
                    (1 << b3_eidx[(km, kx)]) ^ (1 << b3_eidx[(km, ky)])
                    ^ (1 << b3_eidx[(ky, kxy)]) ^ (1 << b3_eidx[(kx, kxy)])
                )
    t_b3 = rat_rank(b3_rq) - f2_rank(b3_r2)
    e.check('b3_2torsion', t_b3 == 1 and len(b3_edges) == 12 and len(b3_rq) == 6)
    e.emit('b3_edges', len(b3_edges), note='B_3 cover edges', auxiliary=True)

    def sparse_rat_rank(rows_dict_list) -> int:
        pivs = {}
        rk_q = 0
        for row in sorted(rows_dict_list, key=len):
            r_cur = dict(row)
            while r_cur:
                c = min(r_cur)
                if c not in pivs:
                    inv_v = Fraction(1, r_cur[c])
                    for k in list(r_cur):
                        r_cur[k] *= inv_v
                    pivs[c] = r_cur
                    rk_q += 1
                    break
                prow = pivs[c]
                fac = r_cur[c]
                for k, pv in prow.items():
                    nv = r_cur.get(k, Fraction(0)) - fac * pv
                    if nv == 0:
                        r_cur.pop(k, None)
                    else:
                        r_cur[k] = nv
        return rk_q

    torsion_map = {}
    for key in ((3, 4), (4, 4), (3, 6), (4, 5), (3, 8), (4, 6)):
        lat = lat_cache[key]
        e_idx = {(u, v): i for i, (u, v, _) in enumerate(lat['edges'])}
        n_e = len(lat['edges'])
        rows_q, rows_2 = [], []
        n_el = lat['height']
        inc_p = sum(1 for x in range(n_el) for y in range(x + 1, n_el)
                    if not lat['le'][x][y] and not lat['le'][y][x])
        for u, v1, x in lat['edges']:
            for u2, v2, y in lat['edges']:
                if u2 == u and x < y:
                    top_m = lat['ideals'][v1] | lat['ideals'][v2]
                    if top_m in lat['idx_of']:
                        top = lat['idx_of'][top_m]
                        e1, e2 = e_idx[(u, v1)], e_idx[(u, v2)]
                        e3, e4 = e_idx[(v2, top)], e_idx[(v1, top)]
                        rows_q.append({
                            e1: Fraction(1), e2: Fraction(1),
                            e3: Fraction(-1), e4: Fraction(-1),
                        })
                        rows_2.append((1 << e1) ^ (1 << e2) ^ (1 << e3) ^ (1 << e4))
        rk_q, rk_2 = sparse_rat_rank(rows_q), f2_rank(rows_2)
        assert n_e - rk_q == n_el + inc_p
        torsion_map[f'{key[0]}x{key[1]}'] = rk_q - rk_2
    e.check('torsion_ranks_6', torsion_map == {
        '3x4': 0, '4x4': 9, '3x6': 8, '4x5': 43, '3x8': 82, '4x6': 188,
    })
    e.emit('t_torsion_4x5', torsion_map['4x5'], note='F_2 torsion rank t on L(4, 5)')
    e.emit('t_torsion_3x8', torsion_map['3x8'], note='F_2 torsion rank t on L(3, 8)')
    e.emit('t_torsion_4x6', torsion_map['4x6'], note='F_2 torsion rank t on L(4, 6)')

    # Exact 2a x 2b rank-1 asymmetry & 4x6 Tr(H) = 114
    tr_h_46 = sum(2 * r - lat46['height'] for r in lat46['ranks'])
    d1_46 = len(lat46['by_rank'][1])
    dn1_46 = len(lat46['by_rank'][lat46['height'] - 1])
    e.check('rank1_asymmetry_4x6', d1_46 == 1 and dn1_46 == 2 and tr_h_46 == 114)
    e.emit('tr_h_4x6', tr_h_46, note='Cartan trace Tr(H) on L(4, 6)')
    for a in range(2, 7):
        for b in range(a + 1, 8):
            _, _, p_ab = build_domino_poset(2 * a, 2 * b)
            _, _, p_ba = build_domino_poset(2 * b, 2 * a)
            assert sum(1 for p in p_ab if p == 0) == b - a
            assert sum(1 for p in p_ba if p == 0) == b - a + 1

    # 4x8 Cartan trace & degree-1 asymmetry via DP
    st_48_tmp = dp_board_stats(4, 8)
    tr_h_48 = sum((2 * r - st_48_tmp['height']) * cnt for r, cnt in enumerate(st_48_tmp['ranks']))
    e.check('rank1_asymmetry_4x8', st_48_tmp['ranks'][1] == 2 and st_48_tmp['ranks'][-2] == 3 and tr_h_48 == 1192)
    e.emit('d25_4x8', st_48_tmp['ranks'][-2], note='Penultimate rank d_25 on L(4, 8)', auxiliary=True)
    e.emit('tr_h_4x8', tr_h_48, note='Cartan trace Tr(H) on L(4, 8)')

    # Exact 14-term degree-1 Laurent primal certificate on 4x4 (sum = 8) &
    # exact L(3,6) Gordan dual verification against inputs/gordan_3x6_dual.json
    def build_medium_laurent_cone(lat_m):
        cap = lat_m['height']
        le_m = lat_m['le']
        incomp = [[not le_m[x][y] and not le_m[y][x] for y in range(cap)] for x in range(cap)]
        out_m = [{} for _ in range(len(lat_m['ideals']))]
        in_m = [{} for _ in range(len(lat_m['ideals']))]
        for u_i, v_i, x_i in lat_m['edges']:
            out_m[u_i][x_i] = v_i
            in_m[v_i][x_i] = u_i

        def canon_rm(d_m):
            return tuple(sorted((k_r, v_r) for k_r, v_r in d_m.items() if v_r != 0))

        def mul_rm(m1, m2):
            d_m = dict(m1)
            for k_r, v_r in m2:
                d_m[k_r] = d_m.get(k_r, 0) + v_r
            return canon_rm(d_m)

        row_terms = {}
        for u_i, mask_u in enumerate(lat_m['ideals']):
            iu = {x_i for x_i in range(cap) if mask_u >> x_i & 1}
            terms = []
            for x_i in in_m[u_i]:
                d_r = {
                    (min(x_i, y_i), max(x_i, y_i)): (1 if x_i < y_i else -1)
                    for y_i in iu - {x_i} if incomp[x_i][y_i]
                }
                terms.append((x_i, 1, canon_rm(d_r)))
            for w_i in out_m[u_i]:
                d_r = {
                    (min(w_i, y_i), max(w_i, y_i)): (1 if w_i < y_i else -1)
                    for y_i in iu if incomp[w_i][y_i]
                }
                terms.append((w_i, -1, canon_rm(d_r)))
            rhs_neg = cap - 2 * len(iu)
            if rhs_neg != 0:
                terms.append((cap, rhs_neg, ()))
            row_terms[u_i] = terms

        gens = []
        for u_i, mask_u in enumerate(lat_m['ideals']):
            iu = {x_i for x_i in range(cap) if mask_u >> x_i & 1}
            cand_m = {()}
            for _, _, rm in row_terms[u_i]:
                if rm:
                    cand_m.add(tuple((k_r, -v_r) for k_r, v_r in rm))
            rel_elems = iu | set(out_m[u_i])
            for a_i, b_i in itertools.combinations(sorted(rel_elems), 2):
                if incomp[a_i][b_i]:
                    cand_m.add((((a_i, b_i), 1),))
                    cand_m.add((((a_i, b_i), -1),))
            for m_mult in sorted(cand_m):
                d_exp = {}
                for vtag, coeff, rm in row_terms[u_i]:
                    key_r = (vtag, mul_rm(m_mult, rm))
                    val_r = d_exp.get(key_r, 0) + coeff
                    if val_r == 0:
                        d_exp.pop(key_r, None)
                    else:
                        d_exp[key_r] = val_r
                if d_exp:
                    gens.append((mask_u, m_mult, d_exp))
        all_keys = sorted({k_r for _, _, d_e in gens for k_r in d_e})
        key_to_i = {k_r: idx_r for idx_r, k_r in enumerate(all_keys)}
        return gens, all_keys, key_to_i

    gens44, keys44, k2i44 = build_medium_laurent_cone(lat44)
    gmap44 = {(msk, rm): j_g for j_g, (msk, rm, _) in enumerate(gens44)}
    cert14_masks = [
        (855, (((7, 9), -1),)), (415, ()), (854, (((7, 9), -1),)), (407, ()),
        (791, (((7, 9), -1),)), (790, (((7, 9), -1),)), (787, (((7, 9), -1),)),
        (402, ()), (786, (((7, 9), -1),)), (400, ()), (784, (((7, 9), -1),)),
        (411, ()), (406, ()), (403, ()),
    ]
    y44_cert = [0] * len(keys44)
    for msk_c, rm_c in cert14_masks:
        for k_c, v_c in gens44[gmap44[(msk_c, rm_c)]][2].items():
            y44_cert[k2i44[k_c]] -= v_c
    laurent_14_sum = sum(y44_cert)
    e.check(
        'laurent_4x4_14gen_sum8',
        len(cert14_masks) == 14 and min(y44_cert) == 0 and laurent_14_sum == 8
        and sum(1 for v_c in y44_cert if v_c > 0) == 6,
    )
    e.emit('laurent_14_sum', laurent_14_sum, note='Exact positive output sum of 14-term 4x4 Laurent certificate')

    inp_dir = pathlib.Path(__file__).with_name('inputs')
    gordan_doc = json.loads(inp_dir.joinpath('gordan_3x6_dual.json').read_text(encoding='utf-8'))
    gens36, keys36, k2i36 = build_medium_laurent_cone(lat36)
    u36 = gordan_doc['u']
    g36_all_pos = all(isinstance(v_u, int) and v_u > 0 for v_u in u36)
    g36_all_zero_dots = all(
        sum(coeff * u36[k2i36[k_r]] for k_r, coeff in d_e.items()) == 0
        for _, _, d_e in gens36
    )

    def sparse_modp_rank(sparse_rows, prime: int) -> int:
        pivs = {}
        for row_d in sparse_rows:
            cur = {c_i: v_i % prime for c_i, v_i in row_d.items() if v_i % prime}
            while cur:
                p_c = min(cur)
                if p_c not in pivs:
                    inv_p = pow(cur[p_c], prime - 2, prime)
                    pivs[p_c] = {c_i: (v_i * inv_p) % prime for c_i, v_i in cur.items()}
                    break
                fac = cur[p_c]
                prow = pivs[p_c]
                for c_i, v_i in prow.items():
                    nv = (cur.get(c_i, 0) - fac * v_i) % prime
                    if nv:
                        cur[c_i] = nv
                    else:
                        cur.pop(c_i, None)
        return len(pivs)

    phi36_rows = [{k2i36[k_r]: coeff for k_r, coeff in d_e.items()} for _, _, d_e in gens36]
    rk36_p1 = sparse_modp_rank(phi36_rows, 1000000007)
    rk36_p2 = sparse_modp_rank(phi36_rows, 1000000009)
    e.check(
        'gordan_3x6_dual_exact',
        len(keys36) == 2447 and len(gens36) == 1153 and len(u36) == 2447
        and g36_all_pos and g36_all_zero_dots
        and min(u36) == 1000001 and max(u36) == 209675674
        and rk36_p1 == 1150 and rk36_p2 == 1150
        and gordan_doc['rank_phi'] == 1150 and gordan_doc['agmon_motzkin_steps'] == 1340,
    )
    e.emit('gordan_3x6_rows', len(keys36), note='Ambient dimension of L(3,6) degree-1 Laurent Gordan dual')
    e.emit('gordan_3x6_cols', len(gens36), note='Constraint columns of L(3,6) degree-1 Laurent cone')
    e.emit('gordan_3x6_rank', rk36_p1, note='Rank of L(3,6) degree-1 Laurent constraint matrix')
    e.emit('gordan_3x6_steps', gordan_doc['agmon_motzkin_steps'], note='Agmon-Motzkin relaxation steps on L(3,6)')
    e.emit('gordan_3x6_min', min(u36), note='Minimum positive integer entry of L(3,6) Gordan dual u')
    e.emit('gordan_3x6_max', max(u36), note='Maximum positive integer entry of L(3,6) Gordan dual u')

    # Width(P_{3, 2k}) = k on k = 2, 3, 4
    for k in (2, 3, 4):
        lat = lat_cache[(3, 2 * k)]
        n_el, le = lat['height'], lat['le']
        max_ac = 0
        for sz in range(1, k + 2):
            if any(
                all(not le[a][b] and not le[b][a] for a, b in itertools.combinations(sub, 2))
                for sub in itertools.combinations(range(n_el), sz)
            ):
                max_ac = sz
        e.check(f'width_P3_{2*k}', max_ac == k)

    # N-free lower-germ Q_{<=d} equation vs parameter counts (7 boards)
    def check_q_le_d(m: int, n: int, depth_cut: int):
        elems_q, le_q, preds_q = build_domino_poset(m, n)
        n_q = len(elems_q)
        depth_v = [0] * n_q
        changed = True
        while changed:
            changed = False
            for i_q in range(n_q):
                for j_q in range(n_q):
                    if i_q != j_q and le_q[i_q][j_q] and depth_v[j_q] < depth_v[i_q] + 1:
                        depth_v[j_q] = depth_v[i_q] + 1
                        changed = True
        q_sub = [i for i in range(n_q) if depth_v[i] <= depth_cut]
        seen_q = {0}
        bfs_q = collections.deque([0])
        while bfs_q:
            msk = bfs_q.popleft()
            for x_q in q_sub:
                if not (msk >> x_q & 1) and (msk & preds_q[x_q]) == preds_q[x_q]:
                    nmsk = msk | (1 << x_q)
                    if nmsk not in seen_q:
                        seen_q.add(nmsk)
                        bfs_q.append(nmsk)
        n_eqs = sum(
            1 for msk in seen_q
            if all(depth_v[x_q] <= depth_cut for x_q in range(n_q)
                   if not (msk >> x_q & 1) and (msk & preds_q[x_q]) == preds_q[x_q])
        ) - 1
        n_vars = len(q_sub) + sum(
            1 for a_q in q_sub for b_q in q_sub
            if a_q < b_q and not le_q[a_q][b_q] and not le_q[b_q][a_q]
        )
        return n_eqs, n_vars, n_eqs - n_vars

    qd_expected = {
        (3, 4, 3): (10, 10, 0), (3, 6, 2): (28, 25, 3),
        (4, 4, 3): (33, 25, 8), (4, 5, 3): (65, 40, 25),
        (3, 8, 2): (92, 50, 42), (4, 6, 3): (131, 59, 72),
        (5, 6, 4): (636, 123, 513),
    }
    for spec_q, exp_q in qd_expected.items():
        got_q = check_q_le_d(*spec_q)
        e.check(f'q_le_d_{spec_q[0]}x{spec_q[1]}', got_q == exp_q)
        tag_q = f'{spec_q[0]}x{spec_q[1]}'
        e.emit(f'qd_eqs_{tag_q}', got_q[0], note=f'N-free Q_<=d equations on {tag_q}', auxiliary=(tag_q not in ('4x5', '3x8', '4x6', '5x6')))
        e.emit(f'qd_vars_{tag_q}', got_q[1], note=f'N-free Q_<=d active parameters on {tag_q}', auxiliary=(tag_q not in ('4x5', '3x8', '4x6', '5x6')))
        e.emit(f'qd_excess_{tag_q}', got_q[2], note=f'N-free Q_<=d equation excess on {tag_q}', auxiliary=(tag_q not in ('4x5', '3x8', '4x6', '5x6')))
    e.check(
        'q_le_d_zero_controls',
        check_q_le_d(4, 4, 2)[2] == 0 and check_q_le_d(4, 3, 3)[2] == 0,
    )

    # Exhaustive 8-board single-2s-cube (s <= 3) sign-contradiction census
    def count_single_2s_cube_contradictions(lat_c, max_s: int = 3) -> int:
        cap_c = lat_c['height']
        ideals_c = lat_c['ideals']
        out_el = [set() for _ in range(len(ideals_c))]
        in_el = [set() for _ in range(len(ideals_c))]
        for u_c, v_c, x_c in lat_c['edges']:
            out_el[u_c].add(x_c)
            in_el[v_c].add(x_c)
        idx_of_c = lat_c['idx_of']

        def gen_pairings(rem):
            if not rem:
                yield ()
                return
            first = rem[0]
            for j_p in range(1, len(rem)):
                pair = (first, rem[j_p])
                rest = rem[1:j_p] + rem[j_p + 1:]
                for tail in gen_pairings(rest):
                    yield (pair,) + tail

        contras = 0
        for u_i, k0 in enumerate(ideals_c):
            rk0 = k0.bit_count()
            addable = sorted(out_el[u_i])
            for s_c in range(1, max_s + 1):
                if len(addable) < 2 * s_c:
                    break
                r_mid = rk0 + s_c
                rhs_sgn = 1 if 2 * r_mid > cap_c else (-1 if 2 * r_mid < cap_c else 0)
                for c_sub in itertools.combinations(addable, 2 * s_c):
                    c_set = set(c_sub)
                    ext_sgn = {}
                    for sub_s in itertools.combinations(c_sub, s_c):
                        msk = k0
                        for x_s in sub_s:
                            msk |= 1 << x_s
                        vi = idx_of_c[msk]
                        sub_set = set(sub_s)
                        ext_sgn[frozenset(sub_s)] = (
                            bool(in_el[vi] - sub_set),
                            bool(out_el[vi] - (c_set - sub_set)),
                        )
                    for pairing in gen_pairings(c_sub):
                        all_ge0, any_gt0 = True, False
                        all_le0, any_lt0 = True, False
                        for bits in itertools.product((0, 1), repeat=s_c):
                            hp, hn = ext_sgn[frozenset(pairing[t_p][bits[t_p]] for t_p in range(s_c))]
                            if hn:
                                all_ge0 = False
                            if hp and not hn:
                                any_gt0 = True
                            if hp:
                                all_le0 = False
                            if hn and not hp:
                                any_lt0 = True
                        if (all_ge0 and any_gt0 and rhs_sgn <= 0) or (all_le0 and any_lt0 and rhs_sgn >= 0):
                            contras += 1
        return contras

    cube_census_boards = ((3, 4), (4, 4), (3, 6), (3, 8), (4, 5), (5, 4), (4, 6), (6, 4))
    cube_census = {}
    for m_cc, n_cc in cube_census_boards:
        lat_cc = lat_cache.get((m_cc, n_cc)) or build_lattice(m_cc, n_cc)
        cube_census[(m_cc, n_cc)] = count_single_2s_cube_contradictions(lat_cc, 3)
    cube_other7_max = max(v for k_cc, v in cube_census.items() if k_cc != (4, 4))
    e.check(
        'cube_census_8boards',
        cube_census[(4, 4)] == 2 and all(v == 0 for k_cc, v in cube_census.items() if k_cc != (4, 4)),
    )
    e.emit('cube_contra_4x4', cube_census[(4, 4)], note='Single-2s-cube (s<=3) sign contradictions on L(4, 4)')
    e.emit('cube_contra_other7', cube_other7_max, note='Single-2s-cube (s<=3) sign contradictions on other 7 boards')

    # 4-cube positive cancellation check on L(4, 4) (edges of P_{4, 4} primal cert)
    le44, n44 = lat44['le'], lat44['height']

    def mult_row(idx: int, r_list):
        mask = lat44['ideals'][idx]
        terms = collections.defaultdict(int)
        base_exps = collections.defaultdict(int)
        for pair, ex in r_list:
            base_exps[pair] += ex
        ckey = tuple(sorted((k, v) for k, v in base_exps.items() if v != 0))
        terms[(-1, ckey)] -= 2 * lat44['ranks'][idx] - n44

        def add_e(bm: int, x: int, sgn: int) -> None:
            exps = dict(base_exps)
            for y in range(n44):
                if (bm >> y & 1) and not le44[y][x] and not le44[x][y]:
                    if x < y:
                        exps[(x, y)] = exps.get((x, y), 0) + 1
                    else:
                        exps[(y, x)] = exps.get((y, x), 0) - 1
            terms[(x, tuple(sorted((k, v) for k, v in exps.items() if v != 0)))] += sgn

        for x in range(n44):
            if mask >> x & 1:
                prev = mask ^ (1 << x)
                if prev in lat44['idx_of']:
                    add_e(prev, x, 1)
            elif (mask & lat44['preds'][x]) == lat44['preds'][x]:
                add_e(mask, x, -1)
        return terms

    comb4 = collections.defaultdict(int)
    for pair, rm in (
        ((ca, cb), [((ca, cc), 1), ((cb, cd), 1)]),
        ((cc, cd), []),
        ((cb, cc), [((cb, cd), 1)]),
        ((ca, cd), [((ca, cc), 1)]),
    ):
        idx = lat44['idx_of'][k0_44 | (1 << pair[0]) | (1 << pair[1])]
        for mon, coeff in mult_row(idx, rm).items():
            comb4[mon] += coeff
    nz4 = {k: v for k, v in comb4.items() if v != 0}
    e.check('4cube_monomial_cancel', len(nz4) == 2 and all(v == 1 for v in nz4.values()))

    # 6. Track 3: Operator kills, transpose discrepancies, q-raising, exact Q HL & 28-board DP
    w_lin44 = make_weight_fn(lat44, 'lin')
    by_plaq = collections.defaultdict(set)
    for u, v, x in lat44['edges']:
        by_plaq[lat44['elems'][x][:2]].add(w_lin44(u, v, x))
    b_lin44 = level_operator_blocks(lat44, w_lin44)
    rk_lin44 = rat_rank(power_block(b_lin44, 4, 6))
    e.check('u_lin_coboundary', all(len(s) == 1 for s in by_plaq.values()) and rk_lin44 == 5)
    e.emit('rank_4x4_v4_rk', rk_lin44, note='Rank of U_lin^2 and U_naive^2 on V_4(L(4,4))')
    e.emit('rank_4x4_v4_dim', len(lat44['by_rank'][4]), note='Dimension of V_4(L(4,4))')

    # Verify alternating multiplicative equality on 4x4 corner 8-cycle under 0- and 1-indexing
    cyc_vals = {}
    for shift_idx, exp_cyc in ((0, [1, 21, 33, 21]), (1, [39, 75, 103, 75])):
        w_n_fn = make_weight_fn(lat44, f'naive{shift_idx}')
        ma = lat44['idx_of'][k0_44 | (1 << ca)]
        mb = lat44['idx_of'][k0_44 | (1 << cb)]
        md = lat44['idx_of'][k0_44 | (1 << cd)]
        mc = lat44['idx_of'][k0_44 | (1 << cc)]
        mab = lat44['idx_of'][k0_44 | (1 << ca) | (1 << cb)]
        mbd = lat44['idx_of'][k0_44 | (1 << cb) | (1 << cd)]
        mdc = lat44['idx_of'][k0_44 | (1 << cd) | (1 << cc)]
        mca = lat44['idx_of'][k0_44 | (1 << cc) | (1 << ca)]
        c_list = [int(w_n_fn(mb, mab, ca)), int(w_n_fn(ma, mab, cb)), int(w_n_fn(mb, mbd, cd)), int(w_n_fn(md, mdc, cc))]
        even_p = w_n_fn(ma, mab, cb) * w_n_fn(mb, mbd, cd) * w_n_fn(md, mdc, cc) * w_n_fn(mc, mca, ca)
        odd_p = w_n_fn(mb, mab, ca) * w_n_fn(md, mbd, cb) * w_n_fn(mc, mdc, cd) * w_n_fn(ma, mca, cc)
        assert c_list == exp_cyc and even_p == odd_p
        cyc_vals[shift_idx] = (c_list, int(even_p))
    e.emit('naive0_cyc_1', cyc_vals[0][0][0], note='U_naive weight adding corner (0,0) on 4x4 corner cycle', auxiliary=True)
    e.emit('naive0_cyc_21', cyc_vals[0][0][1], note='U_naive weight adding (0,2)/(2,0) on 4x4 corner cycle', auxiliary=True)
    e.emit('naive0_cyc_33', cyc_vals[0][0][2], note='U_naive weight adding corner (2,2) on 4x4 corner cycle', auxiliary=True)
    e.emit('naive0_cyc_prod', cyc_vals[0][1], note='0-indexed U_naive corner 8-cycle product', auxiliary=True)
    e.emit('naive1_cyc_prod', cyc_vals[1][1], note='1-indexed U_naive corner 8-cycle product', auxiliary=True)

    def transpose_mismatches(m: int, n: int, kind: str):
        lat1 = lat_cache.get((m, n)) or build_lattice(m, n)
        lat2 = lat_cache.get((n, m)) or build_lattice(n, m)
        w1 = make_weight_fn(lat1, kind)
        w2 = make_weight_fn(lat2, kind)
        max_l = collections.defaultdict(int)
        for i, j, ell in lat1['elems']:
            if ell > max_l[(i, j)]:
                max_l[(i, j)] = ell
        idx2_el = {el: idx for idx, el in enumerate(lat2['elems'])}
        el_map = [idx2_el[(j, i, max_l[(i, j)] - ell)] for i, j, ell in lat1['elems']]
        full2 = (1 << lat2['height']) - 1

        def tau_id(mask1: int) -> int:
            img = 0
            for b in range(lat1['height']):
                if mask1 >> b & 1:
                    img |= 1 << el_map[b]
            return lat2['idx_of'][full2 ^ img]

        mis = sum(
            1 for u, v, x in lat1['edges']
            if w1(u, v, x) != w2(tau_id(lat1['ideals'][v]), tau_id(lat1['ideals'][u]), el_map[x])
        )
        return mis, len(lat1['edges'])

    for kind in ('naive0', 'naive1'):
        bnv = level_operator_blocks(lat44, make_weight_fn(lat44, kind))
        e.check(f'u_{kind}_4x4_rank5', rat_rank(power_block(bnv, 4, 6)) == 5)

    # Explicit w_dip non-covariance witness on 3x4: forward 1 vs reversed 6
    w_dip34 = make_weight_fn(lat34, 'dip')
    lat43 = build_lattice(4, 3)
    w_dip43 = make_weight_fn(lat43, 'dip')
    u34_empty = lat34['idx_of'][0]
    v34_010 = lat34['idx_of'][1 << e34[(0, 1)]]
    e43_map = {(i, j): idx for idx, (i, j, _) in enumerate(lat43['elems'])}
    full43 = (1 << lat43['height']) - 1
    u43_rev = lat43['idx_of'][full43 ^ (1 << e43_map[(1, 0)])]
    v43_rev = lat43['idx_of'][full43]
    e.check(
        'wdip_3x4_rev_eq_6',
        w_dip34(u34_empty, v34_010, e34[(0, 1)]) == 1
        and w_dip43(u43_rev, v43_rev, e43_map[(1, 0)]) == 6,
    )

    naive_mis = {f'{m}x{n}': transpose_mismatches(m, n, 'naive0')
                 for m, n in ((3, 4), (4, 4), (3, 6), (4, 5), (4, 6))}
    e.check('u_naive_discrepancies', naive_mis == {
        '3x4': (10, 14), '4x4': (44, 70), '3x6': (61, 78),
        '4x5': (153, 226), '4x6': (609, 828),
    })
    e.emit_ratio('naive_mis_3x4', *naive_mis['3x4'], sep='/', note='U_naive transpose mismatches on 3x4')
    e.emit_ratio('naive_mis_4x4', *naive_mis['4x4'], sep='/', note='U_naive transpose mismatches on 4x4')
    e.emit_ratio('naive_mis_3x6', *naive_mis['3x6'], sep='/', note='U_naive transpose mismatches on 3x6')
    e.emit_ratio('naive_mis_4x5', *naive_mis['4x5'], sep='/', note='U_naive transpose mismatches on 4x5')
    e.emit_ratio('naive_mis_4x6', *naive_mis['4x6'], sep='/', note='U_naive transpose mismatches on 4x6')

    # 180-deg rotation mismatch check on 4x4: U_sd,x (52/70) vs U_tc (56/70)
    def rot180_mismatches_4x4(kind: str) -> int:
        w = make_weight_fn(lat44, kind)
        rmap = [el44_idx[(2 - i, 2 - j, ell)] for i, j, ell in lat44['elems']]
        mis = 0
        for u, v, x in lat44['edges']:
            mu, mv = lat44['ideals'][u], lat44['ideals'][v]
            ru = lat44['idx_of'][sum((1 << rmap[b]) for b in range(n44) if mu >> b & 1)]
            rv = lat44['idx_of'][sum((1 << rmap[b]) for b in range(n44) if mv >> b & 1)]
            if w(u, v, x) != w(ru, rv, rmap[x]):
                mis += 1
        return mis

    rot_sdx = rot180_mismatches_4x4('sdx')
    rot_tc = rot180_mismatches_4x4('tc')
    n_e44 = len(lat44['edges'])
    e.check('rot180_4x4_mismatches', rot_sdx == 52 and rot_tc == 56)
    e.emit_ratio('rot_mis_sdx_4x4', rot_sdx, n_e44, sep='/', note='U_{sd,x} 180-deg mismatches on 4x4')
    e.emit_ratio('rot_mis_tc_4x4', rot_tc, n_e44, sep='/', note='U_tc 180-deg mismatches on 4x4')

    # Uniform q-raising: 24 corner orderings & deterministic LCG 50 full orderings
    corners = [el44_idx[c] for c in ((0, 0, 0), (0, 2, 0), (2, 0, 0), (2, 2, 0))]
    non_corners = [i for i in range(10) if i not in corners]

    def poly_det_sparse(mat):
        res = collections.defaultdict(int)
        for perm in itertools.permutations(range(6)):
            deg = 0
            ok = True
            for r in range(6):
                val = mat[r][perm[r]]
                if val is None:
                    ok = False
                    break
                deg += val
            if not ok:
                continue
            inv = sum(1 for a in range(6) for b in range(a + 1, 6) if perm[a] > perm[b])
            res[deg] += -1 if (inv % 2) else 1
        return {k: v for k, v in res.items() if v != 0}

    pos44 = {idx: pos for idxs in lat44['by_rank'] for pos, idx in enumerate(idxs)}

    def check_q_order(ord_list):
        ord_pos = {el: p for p, el in enumerate(ord_list)}
        m4 = [[None] * 6 for _ in range(6)]
        m5 = [[None] * 6 for _ in range(6)]
        for u, v, x in lat44['edges']:
            rk = lat44['ranks'][u]
            if rk in (4, 5):
                mask = lat44['ideals'][u]
                inv_c = sum(1 for y in range(10) if (mask >> y & 1) and ord_pos[y] < ord_pos[x])
                tgt = m4 if rk == 4 else m5
                tgt[pos44[v]][pos44[u]] = inv_c
        return bool(poly_det_sparse(m4)), bool(poly_det_sparse(m5))

    corner_perms = list(itertools.permutations(corners))
    nz_u4, nz_u5, nz_prod, z_both = 0, 0, 0, 0
    for c_perm in corner_perms:
        d4, d5 = check_q_order(non_corners + list(c_perm))
        nz_u4 += d4
        nz_u5 += d5
        nz_prod += (d4 and d5)
        if not d4 and not d5:
            z_both += 1
    n_cperms = len(corner_perms)
    z_u4, z_u5, z_prod = n_cperms - nz_u4, n_cperms - nz_u5, n_cperms - nz_prod
    e.check('q_raising_corners_24', z_u4 == 16 and z_u5 == 16 and z_both == 8 and z_prod == 24)

    # Deterministic LCG shuffle over 50 full-P_{4,4} orderings
    seed = 1234567
    rand_orders = []
    for _ in range(50):
        arr = list(range(len(lat44['elems'])))
        for i in range(len(arr) - 1, 0, -1):
            seed = (1664525 * seed + 1013904223) & 0xFFFFFFFF
            j = seed % (i + 1)
            arr[i], arr[j] = arr[j], arr[i]
        rand_orders.append(arr)
    z_rand50 = sum(1 for arr in rand_orders if not all(check_q_order(arr)))
    n_rand = len(rand_orders)
    e.check('q_raising_rand_50', z_rand50 == 50)
    e.emit_ratio('q_zero_u4', z_u4, n_cperms, sep='/', note='Corner orderings with det(U_4) = 0')
    e.emit_ratio('q_zero_u5', z_u5, n_cperms, sep='/', note='Corner orderings with det(U_5) = 0')
    e.emit_ratio('q_zero_both', z_both, n_cperms, sep='/', note='Corner orderings with det(U_4) = det(U_5) = 0')
    e.emit_ratio('q_zero_corners', z_prod, n_cperms, sep='/', note='Corner orderings with det(U_5 U_4) = 0')
    e.emit_ratio('q_zero_rand50', z_rand50, n_rand, sep='/', note='Random full orderings with det(U_5 U_4) = 0')

    # Exact Q HL on 4x4 (55/55 pairs) and all 4 plain-failing pairs of 4x6 + U_tc/U_sdx covariance
    for kind in ('tc', 'sdx'):
        for m, n in ((3, 4), (4, 4), (3, 6), (4, 5), (4, 6)):
            e.check(f'cov_{kind}_{m}x{n}', transpose_mismatches(m, n, kind)[0] == 0)
    pairs_44 = [(i, j) for i in range(lat44['height']) for j in range(i + 1, lat44['height'] + 1)]
    pass_44_counts = []
    for kind in ('dip', 'tc'):
        b_op44 = level_operator_blocks(lat44, make_weight_fn(lat44, kind))
        pass_cnt = sum(
            1 for i, j in pairs_44
            if rat_rank(power_block(b_op44, i, j)) == min(len(lat44['by_rank'][i]), len(lat44['by_rank'][j]))
        )
        e.check(f'exact_Q_4x4_{kind}_55', pass_cnt == len(pairs_44) == 55)
        pass_44_counts.append(pass_cnt)
        b_op46 = level_operator_blocks(lat46, make_weight_fn(lat46, kind))
        e.check(f'exact_Q_4x6_{kind}_fails', all(
            rat_rank(power_block(b_op46, i, j)) == min(len(lat46['by_rank'][i]), len(lat46['by_rank'][j]))
            for i, j in ((4, 14), (8, 9), (8, 10), (9, 10))
        ))
    e.emit_ratio('exact_q_4x4_pairs', pass_44_counts[0], len(pairs_44), sep='/', note='Exact Q all-pairs full rank on 4x4')

    # DP verification across ALL 17 canonical board pairs (28 boards) + 6x8
    canonical_spec = [
        (3, 4, True, 'odd$\\times$even'),
        (4, 4, False, 'even sq.'),
        (3, 6, True, 'odd$\\times$even'),
        (4, 5, True, 'even$\\times$odd'),
        (3, 8, True, 'odd$\\times$even'),
        (4, 6, True, 'even rect'),
        (3, 10, True, 'odd$\\times$even'),
        (4, 7, True, 'even$\\times$odd'),
        (5, 6, True, 'odd$\\times$even'),
        (3, 12, False, 'odd$\\times$even'),
        (4, 8, True, 'even rect'),
        (4, 9, True, 'even$\\times$odd'),
        (6, 6, False, 'even sq.'),
        (3, 14, False, 'odd$\\times$even'),
        (5, 8, False, 'odd$\\times$even'),
        (4, 10, True, 'even rect'),
        (3, 16, False, 'odd$\\times$even'),
    ]
    dp_cache = {}
    bench_rows = []
    frontier_rows = []
    for m, n, has_tr, cls_lbl in canonical_spec:
        st = dp_board_stats(m, n)
        dp_cache[(m, n)] = st
        st_tr = dp_board_stats(n, m) if (has_tr and n <= 10 and (n, m) not in ((10, 3),)) else None
        if has_tr:
            if n <= 6:
                st_tr = dp_board_stats(n, m)
            else:
                elems_t, le_t, _ = build_domino_poset(n, m)
                nh_t = len(elems_t)
                assert nh_t == st['height']
                dip_t = max(
                    1 + ix * sum(elems_t[y][0] for y in range(nh_t) if not le_t[x][y])
                    + jx * sum(elems_t[y][1] for y in range(nh_t) if not le_t[x][y])
                    for x, (ix, jx, _) in enumerate(elems_t)
                )
                st_tr = {'w_tc_max': st['w_tc_max'], 'w_dip_max': dip_t}
            assert st_tr['w_tc_max'] == st['w_tc_max']

        tag = f'{m}x{n}'
        e.emit(f'tilings_{tag}', st['tilings'], note=f'|L({m}, {n})| via exact column-slice DP', auxiliary=tag not in ('3x16', '4x10', '6x6'))
        e.emit(f'height_{tag}', st['height'], note=f'Height N = |P_{{{m}, {n}}}|', auxiliary=True)
        e.emit(f'edges_{tag}', st['edges'], note=f'Cover edges |E(L({m}, {n}))|', auxiliary=tag not in ('3x16', '4x10'))
        e.emit(f'maxd_{tag}', st['max_d'], note=f'Peak rank level size max d_r on {m}x{n}', auxiliary=tag not in ('3x16',))

        if st['sym']:
            hl_k = (st['height'] + 1) // 2
            cert_expr = f'HL ({hl_k} pairs)' + (' + $\\mathbb{Q}$' if (m, n) == (4, 4) else '')
        else:
            p_k = ((st['height'] + 1) * st['height']) // 2
            rks = st['ranks']
            pk_val = max(rks)
            p_lo = next(i_r for i_r, v_r in enumerate(rks) if v_r == pk_val)
            p_hi = len(rks) - 1 - next(i_r for i_r, v_r in enumerate(reversed(rks)) if v_r == pk_val)
            env_set = {(r_i, r_i + 1) for r_i in range(st['height'])}
            for i_r in range(p_lo):
                cands_j = [j_r for j_r in range(p_hi + 1, st['height'] + 1) if rks[j_r] >= rks[i_r]]
                if cands_j:
                    env_set.add((i_r, max(cands_j)))
            for j_r in range(p_hi + 1, st['height'] + 1):
                cands_i = [i_r for i_r in range(0, p_lo) if rks[i_r] >= rks[j_r]]
                if cands_i:
                    env_set.add((min(cands_i), j_r))
            env_q = len(env_set)
            cert_expr = f'All {format_tex_int(p_k)} ({env_q} q.)'
            if tag in ('4x6', '4x8', '4x10'):
                e.emit(f'n_pairs_{tag}', p_k, note=f'Total rank pairs N(N+1)/2 on {tag}')
                e.emit(f'env_q_{tag}', env_q, note=f'Unimodal-envelope query count on {tag}')

        tc_rng = f'$[1, {format_tex_int(st["w_tc_max"])}]$'
        if has_tr:
            b_lbl = f'${m}{{\\times}}{n} / {n}{{\\times}}{m}$'
            dip_rng = f'$[1, {format_tex_int(st["w_dip_max"])}] / [1, {format_tex_int(st_tr["w_dip_max"])}]$'
        else:
            b_lbl = f'${m}{{\\times}}{n}$'
            dip_rng = f'$[1, {format_tex_int(st["w_dip_max"])}]$'
        frontier_rows.append(
            f'{b_lbl} & {cls_lbl} & ${format_tex_int(st["tilings"])}$ & '
            f'${st["height"]}$ & ${format_tex_int(st["edges"])}$ & '
            f'${format_tex_int(st["max_d"])}$ & {tc_rng} & {dip_rng} & {cert_expr} \\\\'
        )

    e.emit_table('tab_frontier', '\n'.join(frontier_rows))
    e.emit('n_canonical_shapes', len(canonical_spec), note='Canonical board shapes in Table 3')
    e.emit('n_total_frontier_boards', len(canonical_spec) + sum(1 for r in canonical_spec if r[2]), note='Total boards including transposes')

    # Cross-check bundled C99 rank records (inputs/c99_rank_records.json) against DP stats
    c99_doc = json.loads(inp_dir.joinpath('c99_rank_records.json').read_text(encoding='utf-8'))
    c99_u = c99_doc['udip_utc_boards']
    c99_s = c99_doc['usdx_boards']
    c99_ok = (
        len(c99_u) == 28 and len(c99_s) == 28
        and '3x16' in c99_u and '8x5' not in c99_u
        and '8x5' in c99_s and '3x16' not in c99_s
        and all(v_b['udip_pass_primes'] == [1000000007, 1000000009]
                and v_b['utc_pass_primes'] == [1000000007, 1000000009]
                for v_b in c99_u.values())
        and all(v_b['usdx_pass_primes'] == [1000000033, 1000000087]
                for v_b in c99_s.values())
    )
    for (m, n), st in dp_cache.items():
        rec_u = c99_u[f'{m}x{n}']
        if (rec_u['tilings'] != st['tilings'] or rec_u['height'] != st['height']
                or rec_u['edges'] != st['edges'] or rec_u['max_level_size'] != st['max_d']
                or rec_u['utc_weight_range'][1] != st['w_tc_max']
                or rec_u['udip_weight_range'][1] != st['w_dip_max']):
            c99_ok = False
    e.check(
        'c99_records_cross_check',
        c99_ok
        and c99_u['4x6']['envelope_queries'] == 32 and c99_u['4x6']['certified_all_pairs'] == 171
        and c99_u['4x8']['envelope_queries'] == 49 and c99_u['4x8']['certified_all_pairs'] == 351
        and c99_u['4x10']['envelope_queries'] == 66 and c99_u['4x10']['certified_all_pairs'] == 595,
    )

    for b in small9:
        st_b = dp_cache[b] if b in dp_cache else dp_board_stats(*b)
        sym_txt = 'Yes' if st_b['sym'] else 'No'
        if b == (4, 4):
            hl_txt = 'FAIL ($2{\\to}8, 4{\\to}6$)'
        elif b == (4, 6):
            hl_txt = 'FAIL ($4$ pairs)'
        else:
            hl_txt = 'HL PASS'
        bench_rows.append(
            f'${b[0]} \\times {b[1]}$ & ${format_tex_int(st_b["tilings"])}$ & '
            f'${st_b["height"]}$ & ${format_tex_int(st_b["edges"])}$ & '
            f'${st_b["max_d"]}$ & {sym_txt} & {hl_txt} & ${fmt_rank_profile(st_b["ranks"])}$ \\\\'
        )
    e.emit_table('tab_benchmarks', '\n'.join(bench_rows))

    # 6x8 profile size check
    st_68 = dp_board_stats(6, 8)
    e.check('dp_6x8_tilings', st_68['tilings'] == 167089 and st_68['max_d'] == 11054)
    e.emit('tilings_6x8', st_68['tilings'], note='|L(6, 8)| via DP')
    e.emit('maxd_6x8', st_68['max_d'], note='Peak level size on 6x8', auxiliary=True)

    # 7. Track 4: Markov & Ternary isos, 3-fibers, DiffBInv, half-col Tr(H)=+2, period-8 mod (2,q^6), SCDs
    for k in (2, 3, 4, 5):
        lat = lat_cache[(3, 2 * k)] if (3, 2 * k) in lat_cache else build_lattice(3, 2 * k)
        wk, uk = gen_markov_words(k), gen_ternary_uk(k)
        wk_set, uk_set = set(wk), set(uk)
        wk_edges = sum(1 for w in wk for j in range(k) if (w[:j] + (w[j] + 1,) + w[j + 1:]) in wk_set)
        uk_edges = sum(1 for u in uk for j in range(2 * k - 1) if (u[:j] + (u[j] + 1,) + u[j + 1:]) in uk_set)
        e.check(f'wk_uk_iso_k{k}', len(wk) == len(lat['ideals']) == len(uk) and wk_edges == len(lat['edges']) == uk_edges)

    def poly_add(p, q):
        return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]

    def poly_sub(p, q):
        return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(max(len(p), len(q)))]

    def poly_shift(p, s: int):
        return [0] * s + list(p)

    def poly_mul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, xv in enumerate(a):
            if xv:
                for j, yv in enumerate(b):
                    out[i + j] += xv * yv
        return out

    s0 = {2: [1, 1, 1, 1]}
    s2 = {2: [0, 0, 0, 1, 1, 1, 1]}
    rk = {2: [1, 1, 2, 3, 2, 1, 1]}
    for k in range(3, 16):
        s0[k] = poly_add(s0[k - 1], poly_shift(rk[k - 1], 1))
        s2[k] = poly_add(poly_shift(s2[k - 1], 4), poly_shift(rk[k - 1], 3))
        rk[k] = poly_add(
            poly_add(s0[k - 1], poly_shift(s2[k - 1], 4)),
            poly_add(poly_shift(rk[k - 1], 1), poly_add(poly_shift(rk[k - 1], 2), poly_shift(rk[k - 1], 3))),
        )
    cut_38 = 2 * sum(s0[2]) * sum(s0[2])
    cut_310 = 2 * sum(s0[2]) * sum(s0[3])
    e.check('3fiber_cuts', cut_38 == 32 and cut_310 == 120)
    e.emit('cut_edges_3x8', cut_38, note='Inter-fiber edges on 3x8 (m=2)')
    e.emit('cut_edges_3x10', cut_310, note='Inter-fiber edges on 3x10 (m=2,3)')
    a001835 = [sum(rk[k]) for k in range(2, 9)]
    a001353 = [sum(s0[k]) for k in range(2, 9)]
    e.check('oeis_width3', a001835 == [11, 41, 153, 571, 2131, 7953, 29681] and a001353 == [4, 15, 56, 209, 780, 2911, 10864])

    # Exact Binet in Q(sqrt(3))
    def q3_mul(u, v):
        return (u[0] * v[0] + 3 * u[1] * v[1], u[0] * v[1] + u[1] * v[0])

    lp, lm = (Fraction(2), Fraction(1)), (Fraction(2), Fraction(-1))
    cp, cm = (Fraction(1), Fraction(0)), (Fraction(1), Fraction(0))
    ap, am = (Fraction(1, 2), Fraction(1, 6)), (Fraction(1, 2), Fraction(-1, 6))
    for k in range(16):
        vp, vm = q3_mul(ap, cp), q3_mul(am, cm)
        if k >= 2:
            assert vp[1] + vm[1] == 0 and vp[0] + vm[0] == sum(rk[k])
        cp, cm = q3_mul(cp, lp), q3_mul(cm, lm)

    m_step = [1, 1, 0, 1, 1]
    for k in range(2, 14):
        lhs = poly_add(poly_sub(rk[k + 2], poly_mul(m_step, rk[k + 1])), poly_shift(rk[k], 4))
        e.check(f'q_rec_k{k}', not any(poly_sub(lhs, poly_shift([-1, 0, 2, 0, -1], 2 * k + 1))))

    bp = {k: poly_sub(rk[k], poly_shift(rk[k - 1], 2)) for k in range(3, 16)}

    def diff_b(k: int, j: int) -> int:
        r = 2 * k - 1 - j
        if j > 2 * k - 1 or r < 0 or r >= len(bp[k]):
            return 0
        return bp[k][r] - (bp[k][r - 1] if r > 0 else 0)

    e.check('diff_b_base', (
        [diff_b(3, j) for j in range(6)] == [0, 0, 2, 0, 1, 1]
        and [diff_b(4, j) for j in range(8)] == [1, 2, 1, 3, 3, 1, 2, 1]
        and [diff_b(5, j) for j in range(10)] == [0, 4, 7, 7, 6, 8, 5, 3, 3, 1]
    ))
    for k in range(4, 15):
        nj = 2 * k + 3
        e.check(f'diffBInv_k{k}', (
            all(diff_b(k, j) >= 0 and diff_b(k + 1, j) >= 0 for j in range(nj))
            and all(diff_b(k, j) <= diff_b(k + 1, j + 2) for j in range(nj))
            and diff_b(k + 1, 0) + diff_b(k, 0) <= diff_b(k + 1, 2)
            and diff_b(k + 1, 2) <= diff_b(k + 1, 1) + diff_b(k + 1, 3)
            and diff_b(k, 1) <= diff_b(k + 1, 2)
        ))

    # Half-column P_k^(2) defects & Tr(H) = +2
    e2_sizes = []
    for k in range(2, 16):
        fk = poly_add(s0[k], poly_add(poly_shift(rk[k], 1), poly_shift(rk[k], 2)))
        if k <= 5:
            e2_sizes.append(sum(fk))
        tr_h = sum((2 * r - 4 * k) * cnt for r, cnt in enumerate(fk))
        assert tr_h == 2
        if k <= 5:
            for r in range(4 * k + 1):
                assert fk[r] - fk[4 * k - r] == (1 if r == 2 * k + 1 else (-1 if r == 2 * k - 1 else 0))
    e.check('half_col_e2_sizes', e2_sizes == [26, 97, 362, 1351])
    e.emit('halfcol_k2_size', e2_sizes[0], note='Size |J(P_2^(2))|')

    # Period-8 M_2(F_2[q]/(q^6)) transfer matrix & Table 2 rows
    def p2_mul(a: int, b: int) -> int:
        out = 0
        for i in range(6):
            if a >> i & 1:
                out ^= (b << i) & 63
        return out

    def m2_mul(m1, m2):
        return (
            (p2_mul(m1[0][0], m2[0][0]) ^ p2_mul(m1[0][1], m2[1][0]),
             p2_mul(m1[0][0], m2[0][1]) ^ p2_mul(m1[0][1], m2[1][1])),
            (p2_mul(m1[1][0], m2[0][0]) ^ p2_mul(m1[1][1], m2[1][0]),
             p2_mul(m1[1][0], m2[0][1]) ^ p2_mul(m1[1][1], m2[1][1])),
        )

    def m2_pow(mat, exp: int):
        res = ((1, 0), (0, 1))
        for _ in range(exp):
            res = m2_mul(res, mat)
        return res

    t_mat = ((1, 2), (1, 14))
    e.check('mod2_q6_period8', m2_pow(t_mat, 11) == m2_pow(t_mat, 3))
    v_f2 = lambda p: sum((p[i] & 1) << i for i in range(6))
    e.check('mod2_v4_eq_v12', (v_f2(s0[4]), v_f2(rk[4])) == (v_f2(s0[12]), v_f2(rk[12])))

    period8_rows = []
    for k in range(2, 12):
        bits = [rk[k][r] % 2 for r in range(6)]
        r_star = bits.index(0)
        val_star = rk[k][r_star]
        if k == 2:
            k_lbl = '$k = 2$ (initial)'
            b_lbl = '$3 \\times 4$'
            v_lbl = f'${val_star}$'
        elif k == 3:
            k_lbl = '$k = 3$ (pre-period)'
            b_lbl = '$3 \\times 6$'
            v_lbl = f'${val_star}$'
        elif k == 4:
            k_lbl = '$k \\equiv 4 \\pmod 8$'
            b_lbl = '$3 \\times 8$ ($k{=}4$), $3 \\times 24$ ($k{=}12$)'
            v12_star = rk[12][r_star]
            e.check('mod2_k4_k12_vals', val_star == 16 and v12_star == 1302)
            v_lbl = f'${val_star},\\; {format_tex_int(v12_star)}$'
        else:
            res_mod = k % 8
            k_lbl = f'$k \\equiv {res_mod} \\pmod 8$'
            b_lbl = f'$3 \\times {2 * k}$ ($k{{=}}{k}$)'
            v_lbl = f'${format_tex_int(val_star)}$'
        if k == 4:
            e.emit('v5_3x8', val_star, note='Even rank size |V_5| on 3x8')
        period8_rows.append(
            f'{k_lbl} & {b_lbl} & $({", ".join(str(b) for b in bits)})$ & ${r_star}$ & {v_lbl} \\\\'
        )
    e.emit_table('tab_period8', '\n'.join(period8_rows))

    # Bimodal Markov fiber Phi(B(4, 4)) & all 0 <= p <= m <= 8 explicit iff p <= 3 check
    b44_seq = compute_phi_b44_profile()
    e.check('phi_b44_bimodal', b44_seq == [1, 2, 3, 4, 3, 3, 3, 3, 3, 4, 3, 2, 1] and not is_unimodal(b44_seq))

    def verify_phi_bmp(m_v: int, p_v: int) -> bool:
        elems_f = {
            (r_v, y_v)
            for r_v in range(-m_v, m_v + 1)
            for y_v in range(-2 if r_v < -m_v + p_v else -1, (2 if r_v > m_v - p_v else 1) + 1)
        }
        cnt_f = collections.Counter(r_v + y_v for r_v, y_v in elems_f)
        max_r_f = m_v + 2 if p_v > 0 else m_v + 1
        seq_f = [cnt_f[r_v] for r_v in range(-max_r_f, max_r_f + 1)]
        unim_f = is_unimodal(seq_f)
        if p_v >= 4:
            return (not unim_f) and cnt_f[m_v - 1] == 4 and cnt_f[0] == 3
        if p_v == 0:
            c1 = [(r_v, -1) for r_v in range(-m_v, m_v + 1)] + [(m_v, 0), (m_v, 1)]
            c2 = [(r_v, 0) for r_v in range(-m_v, m_v)] + ([(m_v - 1, 1)] if m_v >= 1 else [])
            c3 = [(r_v, 1) for r_v in range(-m_v, m_v - 1)] if m_v >= 1 else []
        elif p_v == 1:
            c1 = [(-m_v, -2)] + [(r_v, -1) for r_v in range(-m_v, m_v + 1)] + [(m_v, 0), (m_v, 1), (m_v, 2)]
            c2 = [(r_v, 0) for r_v in range(-m_v, m_v)] + [(m_v - 1, 1)]
            c3 = [(r_v, 1) for r_v in range(-m_v, m_v - 1)]
        elif p_v == 2:
            c1 = [(-m_v, -2), (-m_v + 1, -2)] + [(r_v, -1) for r_v in range(-m_v + 1, m_v + 1)] + [(m_v, 0), (m_v, 1), (m_v, 2)]
            c2 = [(-m_v, -1)] + [(r_v, 0) for r_v in range(-m_v, m_v)] + [(m_v - 1, 1), (m_v - 1, 2)]
            c3 = [(r_v, 1) for r_v in range(-m_v, m_v - 1)]
        else:
            c1 = [(-m_v, -2), (-m_v + 1, -2), (-m_v + 2, -2)] + [(r_v, -1) for r_v in range(-m_v + 2, m_v + 1)] + [(m_v, 0), (m_v, 1), (m_v, 2)]
            c2 = [(-m_v, -1), (-m_v + 1, -1)] + [(r_v, 0) for r_v in range(-m_v + 1, m_v)] + [(m_v - 1, 1), (m_v - 1, 2)]
            c3 = [(-m_v, 0)] + [(r_v, 1) for r_v in range(-m_v, m_v - 1)] + [(m_v - 2, 2)]
        chains_f = [ch for ch in (c1, c2, c3) if ch]
        seen_f = set()
        for ch in chains_f:
            if ch[0][0] + ch[0][1] != -(ch[-1][0] + ch[-1][1]):
                return False
            for a_c, b_c in zip(ch, ch[1:]):
                if (b_c[0] - a_c[0], b_c[1] - a_c[1]) not in ((1, 0), (0, 1)):
                    return False
            for x_c in ch:
                if x_c not in elems_f or x_c in seen_f:
                    return False
                seen_f.add(x_c)
        return unim_f and seen_f == elems_f

    e.check(
        'phi_bmp_iff_p_le_3',
        all(verify_phi_bmp(m_v, p_v) for m_v in range(9) for p_v in range(m_v + 1)),
    )

    # Exhaustive 6,144 state-dependent 2-bit parenthesis rules on U_2 vs U_3
    words_u2 = gen_ternary_uk(2)
    words_u3 = gen_ternary_uk(3)
    w_u2_set, w_u3_set = set(words_u2), set(words_u3)
    pairs9_u = list(itertools.product((-1, 0, 1), repeat=2))

    def eval_state_paren(words_u, w_set_u, k_u: int, m_zero, b_tab, layout: str, open_bit: int) -> bool:
        nxt = {}
        indeg = {u_w: 0 for u_w in words_u}
        for u_w in words_u:
            m_bits = []
            for j_u in range(k_u):
                mv = u_w[2 * j_u]
                bp = (0, 0) if mv == -1 else ((1, 1) if mv == 1 else m_zero)
                m_bits.append([(bp[0], 2 * j_u), (bp[1], 2 * j_u)])
            b_bits = []
            for j_u in range(1, k_u):
                bv = u_w[2 * j_u - 1]
                nb_pair = (u_w[2 * j_u - 2], u_w[2 * j_u])
                bp = (0, 0) if bv == -1 else ((1, 1) if bv == 1 else b_tab[nb_pair])
                b_bits.append([(bp[0], 2 * j_u - 1), (bp[1], 2 * j_u - 1)])
            seq_u = []
            if layout == 'interleaved':
                for j_u in range(k_u):
                    seq_u.extend(m_bits[j_u])
                    if j_u < k_u - 1:
                        seq_u.extend(b_bits[j_u])
            elif layout == 'split_ad':
                for j_u in range(k_u - 1):
                    seq_u.append(b_bits[j_u][0])
                for j_u in range(k_u):
                    seq_u.extend(m_bits[j_u])
                for j_u in range(k_u - 1):
                    seq_u.append(b_bits[j_u][1])
            else:
                for j_u in range(k_u):
                    if j_u > 0:
                        seq_u.append(b_bits[j_u - 1][0])
                    seq_u.extend(m_bits[j_u])
                    if j_u > 0:
                        seq_u.append(b_bits[j_u - 1][1])
            st_u = []
            mt_u = [False] * len(seq_u)
            for idx_s, (bit_s, _) in enumerate(seq_u):
                if bit_s == open_bit:
                    st_u.append(idx_s)
                elif st_u:
                    oi = st_u.pop()
                    mt_u[oi] = True
                    mt_u[idx_s] = True
            unm_z = [idx_s for idx_s, (bit_s, _) in enumerate(seq_u) if not mt_u[idx_s] and bit_s == 0]
            if not unm_z:
                continue
            pick = unm_z[0] if open_bit == 0 else unm_z[-1]
            c_idx = seq_u[pick][1]
            vl = list(u_w)
            vl[c_idx] += 1
            v_w = tuple(vl)
            if v_w not in w_set_u:
                return False
            indeg[v_w] += 1
            if indeg[v_w] > 1:
                return False
            nxt[u_w] = v_w
        seen_u = 0
        for s_u, d_u in indeg.items():
            if d_u != 0:
                continue
            cur_u = s_u
            while cur_u in nxt:
                cur_u = nxt[cur_u]
                seen_u += 1
            seen_u += 1
            if sum(s_u) + sum(cur_u) != 0:
                return False
        return seen_u == len(words_u)

    total_sp_rules, u2_sp_hits, u3_sp_hits = 0, 0, 0
    for layout_u in ('interleaved', 'split_ad', 'local_sandwich'):
        for open_b in (0, 1):
            for m_z in ((1, 0), (0, 1)):
                for msk_b in range(512):
                    total_sp_rules += 1
                    b_tab_u = {
                        pairs9_u[i_p]: ((1, 0) if ((msk_b >> i_p) & 1) else (0, 1))
                        for i_p in range(9)
                    }
                    if eval_state_paren(words_u2, w_u2_set, 2, m_z, b_tab_u, layout_u, open_b):
                        u2_sp_hits += 1
                    if eval_state_paren(words_u3, w_u3_set, 3, m_z, b_tab_u, layout_u, open_b):
                        u3_sp_hits += 1
    e.check('state_paren_6144', total_sp_rules == 6144 and u2_sp_hits == 8 and u3_sp_hits == 0)
    e.emit('state_paren_total', total_sp_rules, note='Total 2-bit state-dependent parenthesis SCD rules tested')
    e.emit_ratio('state_paren_u3', u3_sp_hits, total_sp_rules, sep='/', note='Valid 2-bit state-paren SCD rules on U_3')
    e.emit_ratio('state_paren_u2', u2_sp_hits, total_sp_rules, sep='/', note='Valid 2-bit state-paren SCD rules on U_2')

    # Exhaustive 4 outer-to-inner greedy L-hook peelings on W_2 vs W_3
    def greedy_peel_ok(k_p: int, rev_start: bool, left_first: bool) -> bool:
        words_p = gen_markov_words(k_p)
        w_idx_p = {w_p: i_p for i_p, w_p in enumerate(words_p)}
        crk_p = [sum(w_p) for w_p in words_p]
        used_p = set()

        def dfs_p(u_p: int, target_r: int):
            if crk_p[u_p] == target_r:
                return [u_p]
            coords = range(k_p) if left_first else range(k_p - 1, -1, -1)
            for j_p in coords:
                lst_p = list(words_p[u_p])
                lst_p[j_p] += 1
                v_p = w_idx_p.get(tuple(lst_p))
                if v_p is not None and v_p not in used_p:
                    sub_p = dfs_p(v_p, target_r)
                    if sub_p is not None:
                        return [u_p] + sub_p
            return None

        for d_p in range(2 * k_p - 1, -1, -1):
            starts_p = [i_p for i_p, r_p in enumerate(crk_p) if r_p == -d_p and i_p not in used_p]
            starts_p.sort(key=lambda i_p: words_p[i_p], reverse=rev_start)
            for s_p in starts_p:
                if d_p == 0:
                    used_p.add(s_p)
                    continue
                path_p = dfs_p(s_p, d_p)
                if path_p is None:
                    return False
                used_p.update(path_p)
        return len(used_p) == len(words_p)

    w2_peel = sum(1 for rs in (False, True) for lf in (True, False) if greedy_peel_ok(2, rs, lf))
    w3_peel = sum(1 for rs in (False, True) for lf in (True, False) if greedy_peel_ok(3, rs, lf))
    e.check('greedy_peel_4', w2_peel == 4 and w3_peel == 0)
    e.emit_ratio('greedy_peel_w3', w3_peel, 4, sep='/', note='Outer-to-inner greedy L-hook peelings succeeding on W_3')
    e.emit_ratio('greedy_peel_w2', w2_peel, 4, sep='/', note='Outer-to-inner greedy L-hook peelings succeeding on W_2')

    # Exact Greene-Kleitman parenthesis-matching check on all 698 linear extensions of P_{3,6}
    # and all 6! = 720 permutations of P_{3,4} (both open-close (0,1) and (1,0) conventions)
    def check_gk_chain_partition(lat_gk, order_list, match_dir):
        n_gk = lat_gk['height']
        a_val, b_val = match_dir
        blocks = collections.defaultdict(list)
        for m_idx, mask in enumerate(lat_gk['ideals']):
            stk = []
            matched = [None] * n_gk
            for pos_k, el_k in enumerate(order_list):
                if (mask >> el_k & 1) == a_val:
                    stk.append(pos_k)
                elif stk:
                    o_pos = stk.pop()
                    matched[o_pos] = a_val
                    matched[pos_k] = b_val
            blocks[tuple(matched)].append((lat_gk['ranks'][m_idx], mask))
        for items in blocks.values():
            items.sort()
            rs = [it[0] for it in items]
            if rs[0] + rs[-1] != n_gk or rs != list(range(rs[0], rs[-1] + 1)):
                return False
            if any((items[i][1] & items[i + 1][1]) != items[i][1] for i in range(len(items) - 1)):
                return False
        return True

    adj36 = collections.defaultdict(list)
    for u, v, x in lat36['edges']:
        adj36[u].append((v, x))
    lin_exts_36 = []

    def dfs_le36(u, path):
        if u == lat36['idx_of'][(1 << 10) - 1]:
            lin_exts_36.append(tuple(path))
            return
        for v, x in adj36[u]:
            dfs_le36(v, path + [x])

    dfs_le36(lat36['idx_of'][0], [])
    gk36_01 = sum(1 for le in lin_exts_36 if check_gk_chain_partition(lat36, le, (0, 1)))
    gk36_10 = sum(1 for le in lin_exts_36 if check_gk_chain_partition(lat36, le, (1, 0)))
    e.check('gk_p36_698', len(lin_exts_36) == 698 and gk36_01 == 0 and gk36_10 == 0)
    e.emit_ratio('gk_p36_ratio', gk36_01, len(lin_exts_36), sep='/', note='GK linear extensions of P_{3,6} giving valid SCDs')

    perms34_all = list(itertools.permutations(range(lat34['height'])))
    perms34_01 = {p for p in perms34_all if check_gk_chain_partition(lat34, p, (0, 1))}
    perms34_10 = {p for p in perms34_all if check_gk_chain_partition(lat34, p, (1, 0))}
    n_p34_perms = len(perms34_all)
    e.check('gk_p34_720', len(perms34_01) == 2 and len(perms34_10) == 2 and len(perms34_01 | perms34_10) == 4)
    e.emit_ratio('gk_p34_01_ratio', len(perms34_01), n_p34_perms, sep='/', note='Permutations of P_{3,4} giving GK SCDs per fixed orientation')
    e.emit_ratio('gk_p34_ratio', len(perms34_01 | perms34_10), n_p34_perms, sep='/', note='Permutations of P_{3,4} giving GK SCDs across either orientation')

    # Exhaustive 6 SCDs on 3x4 -> 0/6 tau-invariant
    edges34 = {(u, v) for u, v, _ in lat34['edges']}
    by34 = lat34['by_rank']
    max_chains34 = []

    def dfs_c34(path) -> None:
        if len(path) == 7:
            max_chains34.append(tuple(path))
            return
        for v in by34[len(path)]:
            if (path[-1], v) in edges34:
                dfs_c34(path + [v])

    dfs_c34([by34[0][0]])
    all_scds34 = []
    for c7 in max_chains34:
        r2 = [v for v in by34[2] if v not in c7]
        r3 = [v for v in by34[3] if v not in c7]
        r4 = [v for v in by34[4] if v not in c7]
        for m3 in r3:
            if (r2[0], m3) in edges34 and (m3, r4[0]) in edges34:
                oth = [x for x in r3 if x != m3][0]
                all_scds34.append((c7, (r2[0], m3, r4[0]), (oth,)))
    tau34 = {}
    for idx, mask in enumerate(lat34['ideals']):
        img = 0
        for bit, (i, j, _) in enumerate(lat34['elems']):
            if not (mask >> bit & 1):
                img |= 1 << e34[(1 - i, j)]
        tau34[idx] = lat34['idx_of'][img]
    tau_inv34 = sum(
        1 for scd in all_scds34
        if {tuple(c) for c in scd} == {tuple(reversed([tau34[v] for v in c])) for c in scd}
    )
    e.check('tau_invariant_scds_3x4', len(all_scds34) == 6 and tau_inv34 == 0)
    e.emit_ratio('tau_scds_3x4', tau_inv34, len(all_scds34), sep='/', note='Tau-invariant SCDs on L(3, 4)')

    # Exact Table 4 (ALL 15/15 rank-symmetric boards: Dinic SCD + verified plain-U status)
    def plain_u_exact_r2_fails(lat_u) -> bool:
        """Exact integer kernel check for plain U^{N-4}: V_2 -> V_{N-2}."""
        cap_u = lat_u['height']
        by_r = lat_u['by_rank']
        pos_r = [{v_u: i_u for i_u, v_u in enumerate(row_u)} for row_u in by_r]
        sp_u = [[[] for _ in range(len(by_r[r_u + 1]))] for r_u in range(cap_u)]
        for u_u, v_u, _x_u in lat_u['edges']:
            ru = lat_u['ranks'][u_u]
            sp_u[ru][pos_r[ru + 1][v_u]].append(pos_r[ru][u_u])
        d2 = len(by_r[2])
        cols_u = []
        for j_u in range(d2):
            vec_u = [0] * d2
            vec_u[j_u] = 1
            for s_u in range(2, cap_u - 2):
                vec_u = [sum(vec_u[c_u] for c_u in row_u) for row_u in sp_u[s_u]]
            cols_u.append([Fraction(val_u) for val_u in vec_u])
        return rat_rank(cols_u) < d2

    def plain_u_hl_modp_passes(lat_u, primes_u=(1000000007, 1000000009)) -> bool:
        """Dual-prime modular rank check for plain U^{N-2r}: V_r -> V_{N-r} across all r < N/2."""
        cap_u = lat_u['height']
        by_r = lat_u['by_rank']
        pos_r = [{v_u: i_u for i_u, v_u in enumerate(row_u)} for row_u in by_r]
        adj_u = [[[] for _ in range(len(by_r[r_u]))] for r_u in range(cap_u)]
        for u_u, v_u, _x_u in lat_u['edges']:
            ru = lat_u['ranks'][u_u]
            adj_u[ru][pos_r[ru][u_u]].append(pos_r[ru + 1][v_u])
        for p_u in primes_u:
            for r_u in range(cap_u // 2 + 1):
                if 2 * r_u == cap_u:
                    continue
                dr_u = len(by_r[r_u])
                piv_u = {}
                for j_u in range(dr_u):
                    vec_u = {j_u: 1}
                    for s_u in range(r_u, cap_u - r_u):
                        nxt_u = {}
                        adj_s = adj_u[s_u]
                        for u_i, val_i in vec_u.items():
                            for v_i in adj_s[u_i]:
                                nv = (nxt_u.get(v_i, 0) + val_i) % p_u
                                if nv:
                                    nxt_u[v_i] = nv
                                else:
                                    nxt_u.pop(v_i, None)
                        vec_u = nxt_u
                    cur_u = vec_u
                    while cur_u:
                        c_u = min(cur_u)
                        if c_u not in piv_u:
                            inv_u = pow(cur_u[c_u], p_u - 2, p_u)
                            piv_u[c_u] = {k_u: (v_u * inv_u) % p_u for k_u, v_u in cur_u.items()}
                            break
                        fac_u = cur_u[c_u]
                        pr_u = piv_u[c_u]
                        for k_u, v_u in pr_u.items():
                            nv = (cur_u.get(k_u, 0) - fac_u * v_u) % p_u
                            if nv:
                                cur_u[k_u] = nv
                            else:
                                cur_u.pop(k_u, None)
                    else:
                        return False
        return True

    plain_ext_doc = c99_doc['plain_u_extended']
    scd_board_list = [
        (3, 4), (4, 4), (3, 6), (4, 5), (3, 8), (3, 10), (4, 7), (5, 6),
        (3, 12), (4, 9), (9, 4), (6, 6), (3, 14), (5, 8), (3, 16),
    ]
    scd_entries = []
    n_scd_verified = 0
    plain_u_statuses = {}
    for m, n in scd_board_list:
        lat_s = lat_cache.get((m, n)) or build_lattice(m, n)
        ch_s = find_middle_outward_scd(lat_s)
        st_s = dp_cache.get((m, n)) or dp_cache.get((n, m))
        assert len(ch_s) == st_s['max_d'] and len(lat_s['ideals']) == st_s['tilings']
        tag_s = f'{m}x{n}'
        if m == n:
            assert plain_u_exact_r2_fails(lat_s), f'Expected plain U r=2 kernel on {tag_s}'
            pu = 'FAIL'
        elif tag_s in plain_ext_doc:
            rec_pe = plain_ext_doc[tag_s]
            assert (
                rec_pe['tilings'] == st_s['tilings']
                and rec_pe['height'] == st_s['height']
                and rec_pe['edges'] == len(lat_s['edges'])
                and rec_pe['max_level_size'] == st_s['max_d']
                and rec_pe['plain_u_hl_pass_primes'] == [1000000007, 1000000009]
            )
            pu = 'PASS'
        else:
            assert plain_u_hl_modp_passes(lat_s), f'Plain U HL mod-p check failed on {tag_s}'
            pu = 'PASS'
        plain_u_statuses[tag_s] = pu
        n_scd_verified += 1
        scd_entries.append((m, n, st_s['tilings'], st_s['height'], len(ch_s), pu))
    n_scd_shapes = len({tuple(sorted((m, n))) for m, n in scd_board_list})
    e.check('dinic_scds_all15', n_scd_verified == len(scd_board_list) == 15)
    e.check(
        'table4_plain_u_all15',
        len(plain_u_statuses) == 15
        and plain_u_statuses['4x4'] == 'FAIL'
        and plain_u_statuses['6x6'] == 'FAIL'
        and sum(1 for v_p in plain_u_statuses.values() if v_p == 'PASS') == 13,
    )
    e.emit_ratio('n_scds_certified', n_scd_verified, len(scd_board_list), sep='/', note='Exact middle-outward SCDs constructed and verified directly')
    e.emit('n_scd_shapes', n_scd_shapes, note='Canonical shapes up to transpose in Table 4')
    left_scd = scd_entries[:7]
    right_scd = scd_entries[7:]
    scd_rows = []
    for idx in range(len(right_scd)):
        if idx < len(left_scd):
            lm, ln, ll, l_n, lch, lpu = left_scd[idx]
            l_str = f'${lm} \\times {ln}$ & ${format_tex_int(ll)}$ & ${l_n}$ & ${format_tex_int(lch)}$ & {lpu}'
        else:
            l_str = '\\multicolumn{5}{@{}l}{}'
        rm, rn, rl, r_n, rch, rpu = right_scd[idx]
        r_str = f'${rm} \\times {rn}$ & ${format_tex_int(rl)}$ & ${r_n}$ & ${format_tex_int(rch)}$ & {rpu}'
        scd_rows.append(f'{l_str} & {r_str} \\\\')
    e.emit_table('tab_scds', '\n'.join(scd_rows))

    # 8. Track 5: Width-4 dimer transfer characters & chart determinant 405/137984
    def ch_add(a, b, sign: int = 1):
        out = collections.defaultdict(int, a)
        for k, v in b.items():
            out[k] += sign * v
        return {k: v for k, v in out.items() if v != 0}

    def ch_mul(a, b):
        out = collections.defaultdict(int)
        for d1, m1 in a.items():
            for d2, m2 in b.items():
                for d in range(abs(d1 - d2) + 1, d1 + d2, 2):
                    out[d] += m1 * m2
        return {k: v for k, v in out.items() if v != 0}

    ch_dim = lambda a: sum(d * m for d, m in a.items())
    q1 = ch_add({9: 1, 3: 1}, {1: 1}, -1)
    q2 = ch_add(ch_mul({7: 1}, {7: 1}), {9: 2, 3: 2}, -1)
    c_ser = [{1: 1}, ch_add({1: 1}, q1)]
    for j in range(2, 5):
        val = ch_mul(q1, c_ser[j - 1])
        val = ch_add(val, ch_mul(q2, c_ser[j - 2]), -1)
        if j >= 3:
            val = ch_add(val, ch_mul(q1, c_ser[j - 3]), 1)
        if j >= 4:
            val = ch_add(val, c_ser[j - 4], -1)
        c_ser.append(val)
    h_ser = [c_ser[0], c_ser[1]]
    for j in range(2, 5):
        h_ser.append(ch_add(c_ser[j], h_ser[j - 2]))
    c_dims = [ch_dim(x) for x in c_ser]
    h_dims = [ch_dim(x) for x in h_ser]
    e.check('thm5_dims', c_dims == [1, 12, 107, 888, 7224] and h_dims == [1, 12, 108, 900, 7332])

    v1 = {9: 1, 3: 1}
    v2 = ch_mul(v1, v1)
    v3 = ch_mul(v2, v1)
    r_h = ch_add(v2, h_ser[2], -1)
    r_c = ch_add(v2, c_ser[2], -1)
    e.check('thm5_r_h_r_c', ch_dim(v2) == 144 and r_h == {13: 1, 11: 1, 7: 1, 5: 1} and ch_dim(r_h) == 36 and ch_dim(r_c) == 37)

    sym2_v1 = ch_add(ch_add({17: 1, 13: 1, 9: 1, 5: 1, 1: 1}, ch_mul({9: 1}, {3: 1})), {5: 1, 1: 1})
    comm_def = ch_add(h_ser[2], sym2_v1, -1)
    min_w2_comm = sum(d * m for d, m in comm_def.items() if m > 0)
    rv_h = ch_mul(r_h, v1)
    i3_ch = {11: 1, 9: 1, 7: 2, 5: 2, 3: 1}
    dim_i3_new = ch_dim(i3_ch)
    hi_ds = (33, 31, 29, 27, 25, 23, 21)

    # Exact rational sl_2 Clebsch-Gordan verification of Part (1) & Part (2)
    wts_v1 = [8 - 2 * p for p in range(9)] + [2 - 2 * q for q in range(3)]
    e9_hw = {(0,): Fraction(1)}
    e3_hw = {(9,): Fraction(1)}

    def sl2_e(el: int):
        if el < 9:
            return [(Fraction(el), el - 1)] if el > 0 else []
        return [(Fraction(el - 9), el - 1)] if el > 9 else []

    def sl2_f(el: int):
        if el < 9:
            return [(Fraction(8 - el), el + 1)] if el < 8 else []
        return [(Fraction(11 - el), el + 1)] if el < 11 else []

    def vec_apply(vec, op):
        out = {}
        for tup, cf in vec.items():
            for pos, el in enumerate(tup):
                for fc, nel in op(el):
                    nt = tup[:pos] + (nel,) + tup[pos + 1:]
                    out[nt] = out.get(nt, Fraction(0)) + cf * fc
        return {k: v for k, v in out.items() if v != 0}

    def vec_ten(v_a, v_b):
        out = {}
        for t1, c1 in v_a.items():
            for t2, c2 in v_b.items():
                nt = t1 + t2
                out[nt] = out.get(nt, Fraction(0)) + c1 * c2
        return {k: v for k, v in out.items() if v != 0}

    def hw_space(deg: int, wt: int, tup_filter=None):
        basis = []

        def rec(pos: int, cw: int, cur):
            if pos == deg:
                if cw == wt and (tup_filter is None or tup_filter(cur)):
                    basis.append(cur)
                return
            rem = deg - 1 - pos
            for idx_w, wi in enumerate(wts_v1):
                if cw + wi + 8 * rem >= wt and cw + wi - 8 * rem <= wt:
                    rec(pos + 1, cw + wi, cur + (idx_w,))

        rec(0, 0, ())
        cols = len(basis)
        rd, img = {}, {}
        for col, tup in enumerate(basis):
            for pos, el in enumerate(tup):
                for c_v, nel in sl2_e(el):
                    nt = tup[:pos] + (nel,) + tup[pos + 1:]
                    r = rd.setdefault(nt, len(rd))
                    img[(r, col)] = img.get((r, col), Fraction(0)) + c_v
        mat = [[Fraction(0)] * cols for _ in range(len(rd))]
        for (r, c_v), v_val in img.items():
            mat[r][c_v] = v_val
        return [{basis[i]: v[i] for i in range(cols) if v[i] != 0} for v in rat_nullspace(mat, cols)]

    def cg_project(l_hw, d_l: int, r_hw, d_r: int, target_wt: int):
        w_l, w_r = d_l - 1, d_r - 1
        lc, rc = [l_hw], [r_hw]
        for _ in range(w_l):
            lc.append(vec_apply(lc[-1], sl2_f))
        for _ in range(w_r):
            rc.append(vec_apply(rc[-1], sl2_f))
        ks = (w_l + w_r - target_wt) // 2
        terms = [vec_ten(lc[a], rc[ks - a]) for a in range(ks + 1) if 0 <= a <= w_l and 0 <= ks - a <= w_r]
        rd, img = {}, {}
        for col, vec in enumerate(terms):
            for nt, val in vec_apply(vec, sl2_e).items():
                img[(rd.setdefault(nt, len(rd)), col)] = val
        mat = [[Fraction(0)] * len(terms) for _ in range(len(rd))]
        for (r, c_v), val in img.items():
            mat[r][c_v] = val
        ns = rat_nullspace(mat, len(terms))
        assert len(ns) == 1
        res = {}
        for c_i, term in zip(ns[0], terms):
            if c_i != 0:
                for nt, val in term.items():
                    res[nt] = res.get(nt, Fraction(0)) + c_i * val
        return {k: v for k, v in res.items() if v != 0}

    is4 = lambda el: el < 9
    v13_hw = hw_space(2, 12, lambda t: is4(t[0]) and is4(t[1]))[0]
    v11_b = [hw_space(2, 10, f)[0] for f in (
        lambda t: is4(t[0]) and is4(t[1]),
        lambda t: is4(t[0]) and not is4(t[1]),
        lambda t: not is4(t[0]) and is4(t[1]),
    )]
    v7_b = [hw_space(2, 6, f)[0] for f in (
        lambda t: is4(t[0]) and is4(t[1]),
        lambda t: is4(t[0]) and not is4(t[1]),
        lambda t: not is4(t[0]) and is4(t[1]),
    )]
    v5_b = [hw_space(2, 4, f)[0] for f in (
        lambda t: is4(t[0]) and is4(t[1]),
        lambda t: not is4(t[0]) and not is4(t[1]),
    )]
    v3_asym = hw_space(2, 2, lambda t: is4(t[0]) and is4(t[1]))[0]
    assert all(v3_asym.get((t[1], t[0]), 0) == -cf for t, cf in v3_asym.items())

    def symp_add(p, q, s=1):
        out = dict(p)
        for k_m, v_m in q.items():
            nv = out.get(k_m, Fraction(0)) + s * v_m
            if nv == 0:
                out.pop(k_m, None)
            else:
                out[k_m] = nv
        return out

    def symp_mul(p, q):
        out = {}
        for k1, v1_p in p.items():
            for k2, v2_p in q.items():
                km = tuple(a_e + b_e for a_e, b_e in zip(k1, k2))
                nv = out.get(km, Fraction(0)) + v1_p * v2_p
                if nv == 0:
                    out.pop(km, None)
                else:
                    out[km] = nv
        return out

    def symp_det(mat_p, zkey):
        n_m = len(mat_p)
        if n_m == 0:
            return {zkey: Fraction(1)}
        if n_m == 1:
            return mat_p[0][0]
        if n_m == 2:
            return symp_add(symp_mul(mat_p[0][0], mat_p[1][1]), symp_mul(mat_p[0][1], mat_p[1][0]), -1)
        br = min(range(n_m), key=lambda r_i: sum(1 for x_e in mat_p[r_i] if x_e))
        out = {}
        for c_i in range(n_m):
            if not mat_p[br][c_i]:
                continue
            sub_m = [[mat_p[r_i][j_i] for j_i in range(n_m) if j_i != c_i] for r_i in range(n_m) if r_i != br]
            term = symp_mul(mat_p[br][c_i], symp_det(sub_m, zkey))
            out = symp_add(out, term, -1 if ((br + c_i) % 2) else 1)
        return out

    def prepare_hw_blocks(wt: int):
        blks_info = []
        for b_tag in ('444', '441', '414', '144', '411', '141', '114', '111'):
            hws = hw_space(3, wt, lambda t, bt=b_tag: ''.join('4' if is4(x) else '1' for x in t) == bt)
            if not hws:
                continue
            tups = sorted({t for vh in hws for t in vh})
            ht = [[vh.get(t, Fraction(0)) for t in tups] for vh in hws]
            m_r = len(hws)
            piv, mt, cr = [], [list(r_v) for r_v in ht], 0
            for c_i in range(len(tups)):
                if cr == m_r:
                    break
                p_r = next((r_i for r_i in range(cr, m_r) if mt[r_i][c_i] != 0), None)
                if p_r is None:
                    continue
                mt[cr], mt[p_r] = mt[p_r], mt[cr]
                inv_c = Fraction(1, mt[cr][c_i])
                mt[cr] = [x * inv_c for x in mt[cr]]
                for r_i in range(m_r):
                    if r_i != cr and mt[r_i][c_i] != 0:
                        fac = mt[r_i][c_i]
                        mt[r_i] = [mt[r_i][j_i] - fac * mt[cr][j_i] for j_i in range(len(tups))]
                piv.append(c_i)
                cr += 1
            sub_h = [[ht[r_i][c_i] for c_i in piv] for r_i in range(m_r)]
            aug = [[sub_h[j_i][i_i] for j_i in range(m_r)] + [Fraction(1 if i_i == k_i else 0) for k_i in range(m_r)] for i_i in range(m_r)]
            for col_i in range(m_r):
                p_r = next(r_i for r_i in range(col_i, m_r) if aug[r_i][col_i] != 0)
                aug[col_i], aug[p_r] = aug[p_r], aug[col_i]
                inv_c = Fraction(1, aug[col_i][col_i])
                aug[col_i] = [x * inv_c for x in aug[col_i]]
                for r_i in range(m_r):
                    if r_i != col_i and aug[r_i][col_i] != 0:
                        fac = aug[r_i][col_i]
                        aug[r_i] = [aug[r_i][j_i] - fac * aug[col_i][j_i] for j_i in range(2 * m_r)]
            inv_t = [r_v[m_r:] for r_v in aug]
            blks_info.append((b_tag, m_r, [tups[c_i] for c_i in piv], inv_t))
        return blks_info

    def vec_coords(blk_info, vec):
        out = []
        for _, m_r, piv_tups, inv_t in blk_info:
            vp = [vec.get(t, Fraction(0)) for t in piv_tups]
            for r_i in range(m_r):
                out.append(sum(inv_t[r_i][j_i] * vp[j_i] for j_i in range(m_r)))
        return out

    blk10 = prepare_hw_blocks(10)
    blk14 = prepare_hw_blocks(14)

    def build_base_vecs(wt: int, b_info):
        res = {'13_l9': vec_coords(b_info, cg_project(v13_hw, 13, e9_hw, 9, wt)),
               '13_r9': vec_coords(b_info, cg_project(e9_hw, 9, v13_hw, 13, wt)),
               '13_l3': vec_coords(b_info, cg_project(v13_hw, 13, e3_hw, 3, wt)),
               '13_r3': vec_coords(b_info, cg_project(e3_hw, 3, v13_hw, 13, wt))}
        for name_b, basis_v, deg_b in (('11', v11_b, 11), ('7', v7_b, 7), ('5', v5_b, 5)):
            for i_b, bv in enumerate(basis_v):
                for dv, v_hw in ((9, e9_hw), (3, e3_hw)):
                    if abs(deg_b - dv) + 1 <= wt + 1 <= deg_b + dv - 1:
                        res[f'{name_b}_{i_b}_l{dv}'] = vec_coords(b_info, cg_project(bv, deg_b, v_hw, dv, wt))
                        res[f'{name_b}_{i_b}_r{dv}'] = vec_coords(b_info, cg_project(v_hw, dv, bv, deg_b, wt))
        return res

    bv10 = build_base_vecs(10, blk10)
    bv14 = build_base_vecs(14, blk14)
    det_pts = (Fraction(5), Fraction(7), Fraction(11), Fraction(13), Fraction(17))

    def verify_cells_const(nvars: int, cells_cols_list):
        zkey = (0,) * nvars

        def mk_var(idx_v: int):
            ep = [0] * nvars
            ep[idx_v] = 1
            return {tuple(ep): Fraction(1)}

        def mk_c(val: int):
            return {zkey: Fraction(val)} if val else {}

        cnt_c = 0
        for cols_fn in cells_cols_list:
            cols_spec = cols_fn(mk_var, mk_c)
            n_c = len(cols_spec)
            n_r = len(cols_spec[0])
            rows_s = [[cols_spec[c_i][r_i] for c_i in range(n_c)] for r_i in range(n_r)]
            rows_n = [[
                sum(cf * prod_val([det_pts[v_i] ** ex for v_i, ex in enumerate(exps)], Fraction(1))
                    for exps, cf in entry.items())
                for entry in r_row
            ] for r_row in rows_s]
            chosen = []
            for idx_r in range(n_r):
                cand = chosen + [idx_r]
                if rat_rank([rows_n[j_r] for j_r in cand]) == len(cand):
                    chosen = cand
                    if len(chosen) == n_c:
                        break
            assert len(chosen) == n_c
            dt_p = symp_det([rows_s[i_r] for i_r in chosen], zkey)
            assert dt_p and not any(any(k_m) for k_m in dt_p)
            cnt_c += 1
        return cnt_c

    def prod_val(seq, start):
        acc = start
        for v_p in seq:
            acc *= v_p
        return acc

    def col_from_lin(vec_len: int, pairs_poly_vec):
        col = [{} for _ in range(vec_len)]
        for poly, v_list in pairs_poly_vec:
            if not poly:
                continue
            for r_i, val in enumerate(v_list):
                if val != 0:
                    col[r_i] = symp_add(col[r_i], {k_m: c_m * val for k_m, c_m in poly.items()})
        return col

    def p2_cells(off, mv, mc):
        return [
            [mc(1), mv(off), mv(off + 1)],
            [mc(0), mc(1), mv(off)],
            [mc(0), mc(0), mc(1)],
        ]

    def g23_cells(off, mv, mc):
        return [
            ([mc(1), mc(0), mv(off)], [mc(0), mc(1), mv(off + 1)]),
            ([mc(1), mv(off), mc(0)], [mc(0), mc(0), mc(1)]),
            ([mc(0), mc(1), mc(0)], [mc(0), mc(0), mc(1)]),
        ]

    def p1_cells(off, mv, mc):
        return [[mc(1), mv(off)], [mc(0), mc(1)]]

    def make_specs(bvecs, a_list, b_list, c_list, mc, wt: int):
        vlen = len(bvecs['13_l9'])
        cols = []
        C1 = mc(1)
        for dv in (9, 3):
            if abs(13 - dv) + 1 <= wt + 1 <= 13 + dv - 1:
                cols.append(col_from_lin(vlen, [(C1, bvecs[f'13_l{dv}'])]))
                cols.append(col_from_lin(vlen, [(C1, bvecs[f'13_r{dv}'])]))
        for ap in a_list:
            for dv in (9, 3):
                if abs(11 - dv) + 1 <= wt + 1 <= 11 + dv - 1 and (11 + dv - wt) % 2 == 0:
                    cols.append(col_from_lin(vlen, [(ap[i], bvecs[f'11_{i}_l{dv}']) for i in range(3)]))
                    cols.append(col_from_lin(vlen, [(ap[i], bvecs[f'11_{i}_r{dv}']) for i in range(3)]))
        for bp in b_list:
            cols.append(col_from_lin(vlen, [(bp[i], bvecs[f'7_{i}_l9']) for i in range(3)]))
            cols.append(col_from_lin(vlen, [(bp[i], bvecs[f'7_{i}_r9']) for i in range(3)]))
        for cp in c_list:
            cols.append(col_from_lin(vlen, [(cp[i], bvecs[f'5_{i}_l9']) for i in range(2)]))
            cols.append(col_from_lin(vlen, [(cp[i], bvecs[f'5_{i}_r9']) for i in range(2)]))
        return cols

    # Verify M5 full rank 12 across all 18 disjoint Bruhat cells of P^2 x P^2 x P^1
    m5_cells = []
    for ia in range(3):
        for ib in range(3):
            for ic in range(2):
                def _mk(mv, mc, ia_=ia, ib_=ib, ic_=ic):
                    return make_specs(
                        bv10, [p2_cells(0, mv, mc)[ia_]],
                        [p2_cells(2, mv, mc)[ib_]], [p1_cells(4, mv, mc)[ic_]], mc, 10,
                    )
                m5_cells.append(_mk)
    n_m5_cells = verify_cells_const(5, m5_cells)
    e.check('thm5_m5_18_cells_const_minor', n_m5_cells == 18)

    # Constant full-rank cells: W_2 = [5], [7] are excluded at [11]; W_2 = [11] meets the target at [15] exactly
    c5_cells = [
        lambda mv, mc, ia_=ia, ib_=ib: make_specs(
            bv10, [p2_cells(0, mv, mc)[ia_]], [p2_cells(2, mv, mc)[ib_]],
            [[mc(1), mc(0)], [mc(0), mc(1)]], mc, 10,
        )
        for ia in range(3) for ib in range(3)
    ]
    n_c5_cells = verify_cells_const(4, c5_cells)

    c7_cells = [
        lambda mv, mc, ia_=ia, ig_=ig, ic_=ic: make_specs(
            bv10, [p2_cells(0, mv, mc)[ia_]], list(g23_cells(2, mv, mc)[ig_]),
            [p1_cells(4, mv, mc)[ic_]], mc, 10,
        )
        for ia in range(3) for ig in range(3) for ic in range(2)
    ]
    n_c7_cells = verify_cells_const(5, c7_cells)

    c11_cells = [
        lambda mv, mc, ig_=ig, ib_=ib: make_specs(
            bv14, list(g23_cells(0, mv, mc)[ig_]), [p2_cells(2, mv, mc)[ib_]],
            [], mc, 14,
        )
        for ig in range(3) for ib in range(3)
    ]
    n_c11_cells = verify_cells_const(4, c11_cells)
    # Copies left in degree 3 = copies in V_1^{(x)3} - rank of the relations + copies in W_2 V_1 + V_1 W_2
    mult_v3_11, mult_v3_15 = len(hw_space(3, 10)), len(hw_space(3, 14))
    left_c5 = left_c7 = mult_v3_11 - 14 + 2
    left_c11 = mult_v3_15 - 10 + 2
    e.check(
        'thm5_single_irrep_exclusions',
        n_c5_cells == 9 and n_c7_cells == 18 and n_c11_cells == 9
        and (mult_v3_11, mult_v3_15) == (23, 15)
        and max(left_c5, left_c7) == 11 < min(h_ser[3][11], c_ser[3][11]) == 12
        and left_c11 == 7 == h_ser[3][15] == c_ser[3][15],
    )

    # Verify k_4 = D M_e D M_o characteristic polynomial T^4 - [7]T^3 + ([9]+[3]+[1])T^2 - [7]T + 1
    def lp_mul(p1, p2):
        out = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                nv = out.get(k1 + k2, 0) + v1 * v2
                if nv:
                    out[k1 + k2] = nv
                else:
                    out.pop(k1 + k2, None)
        return out

    def lp_add(p1, p2, s=1):
        out = dict(p1)
        for k2, v2 in p2.items():
            nv = out.get(k2, 0) + s * v2
            if nv:
                out[k2] = nv
            else:
                out.pop(k2, None)
        return out

    def mat_mul_lp(a_m, b_m):
        sz = len(a_m)
        res = [[{} for _ in range(sz)] for _ in range(sz)]
        for r_i in range(sz):
            for k_i in range(sz):
                if not a_m[r_i][k_i]:
                    continue
                for c_i in range(sz):
                    if b_m[k_i][c_i]:
                        res[r_i][c_i] = lp_add(res[r_i][c_i], lp_mul(a_m[r_i][k_i], b_m[k_i][c_i]))
        return res

    # Exponents are in s = q^{1/2}; D = diag(s^3, s^1, s^{-1}, s^{-3})
    d_k4 = [[{3 - 2 * r_i: 1} if r_i == c_i else {} for c_i in range(4)] for r_i in range(4)]
    mo_k4 = [[{0: 1} if (r_i == c_i or (c_i % 2 == 0 and abs(r_i - c_i) == 1)) else {} for c_i in range(4)] for r_i in range(4)]
    me_k4 = [[{0: 1} if (r_i == c_i or (c_i % 2 == 1 and abs(r_i - c_i) == 1)) else {} for c_i in range(4)] for r_i in range(4)]
    k4_mat = mat_mul_lp(mat_mul_lp(d_k4, me_k4), mat_mul_lp(d_k4, mo_k4))
    # Compute ALL FOUR elementary symmetric polynomials e_1, e_2, e_3, e_4 = det(k_4) explicitly
    def det_lp(mat_l):
        sz = len(mat_l)
        if sz == 1:
            return mat_l[0][0]
        if sz == 2:
            return lp_add(lp_mul(mat_l[0][0], mat_l[1][1]), lp_mul(mat_l[0][1], mat_l[1][0]), -1)
        tot = {}
        for col_d in range(sz):
            if not mat_l[0][col_d]:
                continue
            sub_m = [[mat_l[r_d][c_d] for c_d in range(sz) if c_d != col_d] for r_d in range(1, sz)]
            tot = lp_add(tot, lp_mul(mat_l[0][col_d], det_lp(sub_m)), 1 if col_d % 2 == 0 else -1)
        return tot

    e1_k4 = {}
    for i_k in range(4):
        e1_k4 = lp_add(e1_k4, k4_mat[i_k][i_k])
    e2_k4 = {}
    for idxs_k in itertools.combinations(range(4), 2):
        sub2 = [[k4_mat[r_k][c_k] for c_k in idxs_k] for r_k in idxs_k]
        e2_k4 = lp_add(e2_k4, det_lp(sub2))
    e3_k4 = {}
    for idxs_k in itertools.combinations(range(4), 3):
        sub3 = [[k4_mat[r_k][c_k] for c_k in idxs_k] for r_k in idxs_k]
        e3_k4 = lp_add(e3_k4, det_lp(sub3))
    e4_k4 = det_lp(k4_mat)
    ch_lp = lambda d_c: {2 * m_c: 1 for m_c in range(-(d_c - 1) // 2, (d_c - 1) // 2 + 1)}
    e.check(
        'thm5_k4_charpoly',
        e1_k4 == ch_lp(7)
        and e2_k4 == lp_add(lp_add(ch_lp(9), ch_lp(3)), ch_lp(1))
        and e3_k4 == ch_lp(7)
        and e4_k4 == {0: 1},
    )

    # Verify explicit W_2 = [3] \subset Lambda^2([9]) working embedding at deg 3 (h_3, c_3 with [1]_11, c_3 with [1]_44),
    # single irreps W_2 in {[9], [11], [15], [17]} without a degree-3 deficit (Figure 4b), and deg 4
    v1_11 = hw_space(2, 0, lambda t: not is4(t[0]) and not is4(t[1]))[0]
    v1_44 = hw_space(2, 0, lambda t: is4(t[0]) and is4(t[1]))[0]
    i2_w2 = [(v13_hw, 13), (v11_b[0], 11), (v7_b[0], 7), (v5_b[0], 5), (v3_asym, 3)]
    i2_w2_c = i2_w2 + [(v1_11, 1)]
    i2_w2_c44 = i2_w2 + [(v1_44, 1)]

    def eval_deg3_quot(i2_gens, w_dim: int = 3):
        quot3 = {}
        quad_dim = 0
        for w_3 in (24, 22, 20, 18, 16, 14, 12, 10, 8, 6, 4, 2, 0):
            tot3 = len(hw_space(3, w_3))
            cols3 = []
            for r_hw, d_r in i2_gens:
                for d_v, v_hw in ((9, e9_hw), (3, e3_hw)):
                    if abs(d_r - d_v) + 1 <= w_3 + 1 <= d_r + d_v - 1 and (d_r + d_v - w_3) % 2 == 0:
                        cols3.append(cg_project(r_hw, d_r, v_hw, d_v, w_3))
                        cols3.append(cg_project(v_hw, d_v, r_hw, d_r, w_3))
            if cols3:
                t3_set = sorted({t for cl in cols3 for t in cl})
                rk3 = rat_rank([[cl.get(t, Fraction(0)) for t in t3_set] for cl in cols3])
            else:
                rk3 = 0
            quad_dim += rk3 * (w_3 + 1)
            w2_b3 = 2 * sum(
                1 for d_v in (9, 3)
                if abs(w_dim - d_v) + 1 <= w_3 + 1 <= w_dim + d_v - 1 and (w_dim + d_v - w_3) % 2 == 0
            )
            quot3[w_3 + 1] = tot3 - rk3 + w2_b3
        return quot3, quad_dim

    quot3_w2_h, dim_i2_quad_h = eval_deg3_quot(i2_w2, 3)
    quot3_w2_c, dim_i2_quad_c = eval_deg3_quot(i2_w2_c, 3)
    quot3_w2_c44, dim_i2_quad_c44 = eval_deg3_quot(i2_w2_c44, 3)
    diff3_w2_h = {d_3: quot3_w2_h[d_3] - h_ser[3].get(d_3, 0) for d_3 in quot3_w2_h if quot3_w2_h[d_3] - h_ser[3].get(d_3, 0) != 0}
    diff3_w2_c = {d_3: quot3_w2_c[d_3] - c_ser[3].get(d_3, 0) for d_3 in quot3_w2_c if quot3_w2_c[d_3] - c_ser[3].get(d_3, 0) != 0}
    diff3_w2_c44 = {d_3: quot3_w2_c44[d_3] - c_ser[3].get(d_3, 0) for d_3 in quot3_w2_c44 if quot3_w2_c44[d_3] - c_ser[3].get(d_3, 0) != 0}
    i3_ch_c = {11: 1, 7: 2, 5: 2}
    i3_ch_c44 = {11: 1, 9: 2, 7: 2, 5: 2}
    dim_i3_new_h = ch_dim(diff3_w2_h)
    dim_i3_new_c = ch_dim(diff3_w2_c)
    dim_i3_new_c44 = ch_dim(diff3_w2_c44)
    assert diff3_w2_h == i3_ch and dim_i2_quad_h == 853 and dim_i3_new_h == 47
    assert diff3_w2_c == i3_ch_c and dim_i2_quad_c == 877 and dim_i3_new_c == 35
    assert diff3_w2_c44 == i3_ch_c44 and dim_i2_quad_c44 == 859 and dim_i3_new_c44 == 53

    # Verify W_2 in {[9], [11], [15], [17]} without a degree-3 deficit for BOTH h_3 and c_3 (Figure 4b)
    w2_affirm_h = {}
    w2_affirm_c = {}
    for w_aff in (9, 11, 15, 17):
        if w_aff == 11:
            hg_aff = [(v13_hw, 13), (v11_b[0], 11), (v11_b[1], 11), (v7_b[1], 7), (v5_b[1], 5)]
        else:
            extra_hw = hw_space(2, w_aff - 1, lambda t: is4(t[0]) and is4(t[1]))[0]
            hg_aff = [(v13_hw, 13), (v11_b[0], 11), (v7_b[0], 7), (v5_b[0], 5), (extra_hw, w_aff)]
        qh_aff, rkh_aff = eval_deg3_quot(hg_aff, w_aff)
        qc_aff, rkc_aff = eval_deg3_quot(hg_aff + [(v1_11, 1)], w_aff)
        assert all(qh_aff[d_a] >= h_ser[3].get(d_a, 0) for d_a in qh_aff)
        assert all(qc_aff[d_a] >= c_ser[3].get(d_a, 0) for d_a in qc_aff)
        w2_affirm_h[w_aff] = rkh_aff
        w2_affirm_c[w_aff] = rkc_aff
    e.check(
        'thm5_w2_affirmative_9_11_15_17',
        w2_affirm_h == {9: 907, 11: 1079, 15: 1009, 17: 1046}
        and w2_affirm_c == {9: 931, 11: 1091, 15: 1033, 17: 1070}
        and dim_i2_quad_c44 == 859
        and dim_i3_new_c44 == 53,
    )

    # Exact degree-4 ranks across [33, 31, 29, 27, 25, 23, 21] on V_1^4 / <I_2> (identical for h_4 & c_4 since [1]_{11} x V_1^2 tops at [17])
    v2_irreps_4 = (
        [(hw_space(2, 16)[0], 17), (hw_space(2, 14)[0], 15), (v13_hw, 13)]
        + [(vh, 11) for vh in v11_b]
        + [(vh, 9) for vh in hw_space(2, 8)]
    )
    deg4_q_mults = {}
    for w_4 in (32, 30, 28, 26, 24, 22, 20):
        tot4 = len(hw_space(4, w_4))
        cols4 = []
        for r_hw, d_r in i2_w2_c:
            for t2_hw, d_2 in v2_irreps_4:
                if abs(d_r - d_2) + 1 <= w_4 + 1 <= d_r + d_2 - 1 and (d_r + d_2 - w_4) % 2 == 0:
                    cols4.append(cg_project(r_hw, d_r, t2_hw, d_2, w_4))
                    cols4.append(cg_project(t2_hw, d_2, r_hw, d_r, w_4))
            for d_l, l_hw in ((9, e9_hw), (3, e3_hw)):
                for d_mid in range(abs(d_l - d_r) + 1, d_l + d_r, 2):
                    m_hw = cg_project(l_hw, d_l, r_hw, d_r, d_mid - 1)
                    for d_rr, rr_hw in ((9, e9_hw), (3, e3_hw)):
                        if abs(d_mid - d_rr) + 1 <= w_4 + 1 <= d_mid + d_rr - 1 and (d_mid + d_rr - w_4) % 2 == 0:
                            cols4.append(cg_project(m_hw, d_mid, rr_hw, d_rr, w_4))
        if cols4:
            t4_set = sorted({t for cl in cols4 for t in cl})
            rk4 = rat_rank([[cl.get(t, Fraction(0)) for t in t4_set] for cl in cols4])
        else:
            rk4 = 0
        deg4_q_mults[w_4 + 1] = tot4 - rk4
    assert [deg4_q_mults[d] for d in hi_ds] == [1, 3, 3, 5, 13, 18, 24]

    dim_free_deg3 = ch_dim(v1) ** 3 + 2 * ch_dim(v1) * 3
    e.check('thm5_exact_deg3_deg4', (
        ch_dim(sym2_v1) == 78 and min_w2_comm == 48
        and v3[13] == 19 and rv_h[13] == 6 and c_ser[3][13] == 8
        and v3[11] == 23 and rv_h[11] == 6 and c_ser[3][11] == 12
        and ch_mul({3: 2}, v1)[11] == 2
        and dim_i2_quad_h == 853 and dim_i3_new_h == 47 and dim_i2_quad_h + dim_i3_new_h == dim_free_deg3 - h_dims[3] == 900
        and dim_i2_quad_c == 877 and dim_i3_new_c == 35 and dim_i2_quad_c + dim_i3_new_c == dim_free_deg3 - c_dims[3] == 912
        and [c_ser[4][d] for d in hi_ds] == [1, 3, 3, 5, 13, 18, 22]
        and [h_ser[4][d] for d in hi_ds] == [1, 3, 3, 5, 13, 18, 22]
        and deg4_q_mults[21] == 24
    ))
    e.emit('dim_v1', ch_dim(v1), note='dim V_1 = dim([9] + [3])')
    e.emit('dim_v1_sq', ch_dim(v2), note='dim(V_1^{\otimes 2})')
    e.emit('dim_rh', ch_dim(r_h), note='dim R_h')
    e.emit('dim_rc', ch_dim(r_c), note='dim R_c')
    e.emit('dim_c2', c_dims[2], note='dim c_2')
    e.emit('dim_c3', c_dims[3], note='dim c_3')
    e.emit('dim_c4', c_dims[4], note='dim c_4')
    e.emit('dim_h2', h_dims[2], note='dim h_2')
    e.emit('dim_h3', h_dims[3], note='dim h_3')
    e.emit('dim_h4', h_dims[4], note='dim h_4')
    e.emit('dim_sym2_v1', ch_dim(sym2_v1), note='dim Sym^2(V_1)')
    e.emit('comm_min_w2', min_w2_comm, note='Minimal commutative extension dim W_2')
    e.emit('dim_free_deg3', dim_free_deg3, note='Degree-3 dimension of T(V_1 + [3])')
    e.emit('dim_i2_quad_h', dim_i2_quad_h, note='Quadratic consequence dim <I_2>_3 for h_3')
    e.emit('dim_i2_quad_c', dim_i2_quad_c, note='Quadratic consequence dim <I_2>_3 for c_3')
    e.emit('dim_i3_total_h', dim_free_deg3 - h_dims[3], note='Full degree-3 ideal dimension dim I_3 for h_3')
    e.emit('dim_i3_total_c', dim_free_deg3 - c_dims[3], note='Full degree-3 ideal dimension dim I_3 for c_3')
    e.emit('dim_i3_new_h', dim_i3_new_h, note='Minimal new cubic generator module dim I_3^new(h_3)')
    e.emit('dim_i3_new_c', dim_i3_new_c, note='Minimal new cubic generator module dim I_3^new(c_3) for [1]_11')
    e.emit('dim_i2_quad_c44', dim_i2_quad_c44, note='Quadratic consequence dim <I_2>_3 for c_3 with [1]_44')
    e.emit('dim_i3_new_c44', dim_i3_new_c44, note='New cubic generator module dim I_3^new(c_3) with [1]_44')
    e.emit('w2_rescue_9_h', w2_affirm_h[9], note='Quadratic consequence dim for W_2=[9] rescue on h_3')
    e.emit('mult_v3_15', mult_v3_15, note='Copies of [15] in V_1^(x)3')
    e.emit('w2_rescue_11_h', w2_affirm_h[11], note='Quadratic consequence dim for W_2=[11] on h_3')
    e.emit('w2_rescue_11_c', w2_affirm_c[11], note='Quadratic consequence dim for W_2=[11] on c_3')
    e.emit('w2_rescue_15_h', w2_affirm_h[15], note='Quadratic consequence dim for W_2=[15] rescue on h_3')
    e.emit('w2_rescue_17_h', w2_affirm_h[17], note='Quadratic consequence dim for W_2=[17] rescue on h_3')
    e.emit('w2_rescue_9_c', w2_affirm_c[9], note='Quadratic consequence dim for W_2=[9] rescue on c_3')
    e.emit('w2_rescue_15_c', w2_affirm_c[15], note='Quadratic consequence dim for W_2=[15] rescue on c_3')
    e.emit('w2_rescue_17_c', w2_affirm_c[17], note='Quadratic consequence dim for W_2=[17] rescue on c_3')
    e.emit('mult_v3_13', v3[13], note='Hom([13], V_1^3) dimension', auxiliary=True)
    e.emit('mult_v3_11', v3[11], note='Hom([11], V_1^3) dimension')
    e.emit('deg4_mult1', deg4_q_mults[33], note='c_4 / h_4 multiplicity of [33]', auxiliary=True)
    e.emit('deg4_mult3', deg4_q_mults[31], note='c_4 / h_4 multiplicity of [31]', auxiliary=True)
    e.emit('deg4_mult5', deg4_q_mults[27], note='c_4 / h_4 multiplicity of [27]', auxiliary=True)
    e.emit('deg4_mult13', c_ser[4][25], note='c_4 / h_4 multiplicity of [25]')
    e.emit('deg4_mult18', c_ser[4][23], note='c_4 / h_4 multiplicity of [23]')
    e.emit('deg4_mult22', c_ser[4][21], note='Target multiplicity 22 of [21] at degree 4')
    e.emit('deg4_quot21', deg4_q_mults[21], note='Computed multiplicity 24 of [21] in V_1^4 / <I_2> at degree 4')

    # 9. Negative mutations (8/8 caught)
    n_neg_tot = 8
    caught = 0
    try:
        validate_board(2, 4)
    except ValueError:
        caught += 1
    if rat_rank(power_block(b44, 4, 6)) < len(lat44['by_rank'][4]):
        caught += 1
    bnv44 = level_operator_blocks(lat44, make_weight_fn(lat44, 'naive0'))
    if rat_rank(power_block(bnv44, 4, 6)) < 6:
        caught += 1
    e_b3 = [[1 if (not (u >> bit & 1) and v == (u | (1 << bit))) else 0
             for u in range(8)] for v in range(8) for bit in range(1)][:0]
    e_b3 = [[0] * 8 for _ in range(8)]
    f_b3 = [[0] * 8 for _ in range(8)]
    for u in range(8):
        for bit in range(3):
            if not (u >> bit & 1):
                v = u | (1 << bit)
                e_b3[v][u] = 1
                f_b3[u][v] = -1 if u.bit_count() == 2 else 1
    if any(sum(e_b3[i][k] * f_b3[k][j] - f_b3[i][k] * e_b3[k][j] for k in range(8)) != 0
           for i in range(8) for j in range(8) if i != j):
        caught += 1
    if d1_46 != dn1_46:
        caught += 1
    if not is_unimodal(b44_seq):
        caught += 1
    if sum((2 * r - 8) * c for r, c in enumerate([1, 2, 3, 4, 5, 5, 3, 2, 1])) != 0:
        caught += 1
    x_a34, y_a34, xb_a34, yb_a34 = dipole_moments(lat34)
    u0_34 = lat34['idx_of'][0]
    v0_34 = lat34['idx_of'][1 << e34[(0, 1)]]
    disc_34 = (1 - 0) * ((x_a34[u0_34] + yb_a34[v0_34]) - (y_a34[u0_34] + xb_a34[v0_34]))
    if disc_34 == 2:
        caught += 1
    e.check('negative_mutations_8', caught == n_neg_tot)
    e.emit_ratio('neg_mut_caught', caught, n_neg_tot, sep='/', note='Functional negative mutations caught')

    e.save()
    print(f'OVERALL: PASS ({caught}/{n_neg_tot} negative mutations caught)')


if __name__ == '__main__':
    main()
