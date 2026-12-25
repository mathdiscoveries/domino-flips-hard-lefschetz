#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Fast single-threaded exact unimodal-envelope all-pairs rank verifier mod P.
 *
 * Certifies full rank min(|V_i|, |V_j|) for ALL 0 <= i < j <= N on a graded
 * lattice with unimodal level sizes d_0 <= ... <= d_peak >= ... >= d_N by:
 *   1. Verifying unimodality of (d_0, ..., d_N) directly,
 *   2. Checking all N 1-step maps U_r: V_r -> V_{r+1} (certifying all intra-slope
 *      pairs j <= p_hi by composition of injections and i >= p_lo by surjections),
 *   3. Checking all extreme peak-straddling pairs (i, j*(i)) for i < p_lo and
 *      (i*(j), j) for j > p_hi (certifying every straddling pair (i, j) via
 *      U^{b-a} = U^{b-c} U^{c-a}).
 *
 * CLI options (every long option has a single-letter alias; -h prints help):
 *   -p, --prime PRIME   Odd prime modulus (3 <= PRIME < 2^32)
 *   -h, --help          Show usage and exit 0
 */

static void print_usage(const char *prog) {
    printf(
        "Usage: %s -p PRIME\n"
        "Options:\n"
        "  -p, --prime PRIME  Prime modulus (3 <= PRIME < 2^32, required)\n"
        "  -h, --help         Show this help message and exit\n",
        prog
    );
}

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1;
    a %= p;
    while (e) {
        if (e & 1) r = (__uint128_t)r * a % p;
        a = (__uint128_t)a * a % p;
        e >>= 1;
    }
    return r;
}

static int rank_mod_p(uint32_t *mat, int nrows, int ncols, uint64_t p) {
    int rk = 0;
    for (int col = 0; col < ncols && rk < nrows; col++) {
        int piv = -1;
        for (int r = rk; r < nrows; r++) {
            if (mat[(size_t)r * ncols + col] != 0) {
                piv = r;
                break;
            }
        }
        if (piv < 0) continue;
        if (piv != rk) {
            for (int c = col; c < ncols; c++) {
                uint32_t tmp = mat[(size_t)rk * ncols + c];
                mat[(size_t)rk * ncols + c] = mat[(size_t)piv * ncols + c];
                mat[(size_t)piv * ncols + c] = tmp;
            }
        }
        uint64_t inv = mod_pow(mat[(size_t)rk * ncols + col], p - 2, p);
        for (int c = col; c < ncols; c++) {
            mat[(size_t)rk * ncols + c] =
                (uint32_t)((__uint128_t)mat[(size_t)rk * ncols + c] * inv % p);
        }
        uint32_t *prow = mat + (size_t)rk * ncols;
        for (int r = rk + 1; r < nrows; r++) {
            uint32_t *row = mat + (size_t)r * ncols;
            uint32_t factor = row[col];
            if (!factor) continue;
            uint64_t mf = p - factor;
            for (int c = col; c < ncols; c++) {
                row[c] = (uint32_t)((row[c] + mf * prow[c]) % p);
            }
        }
        rk++;
    }
    return rk;
}

int main(int argc, char **argv) {
    uint64_t P = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_usage(argv[0]);
            return 0;
        } else if ((strcmp(argv[i], "-p") == 0 ||
                    strcmp(argv[i], "--prime") == 0) && i + 1 < argc) {
            P = strtoull(argv[++i], NULL, 10);
        } else {
            fprintf(stderr, "Unknown or incomplete argument: %s\n", argv[i]);
            print_usage(argv[0]);
            return 1;
        }
    }
    if (P < 3 || P >= (1ULL << 32)) {
        fprintf(stderr, "Option -p/--prime requires 3 <= PRIME < 2^32.\n");
        print_usage(argv[0]);
        return 1;
    }

    int V, N, E;
    if (scanf("%d %d %d", &V, &N, &E) != 3) return 2;
    int *rank_of = (int *)malloc((size_t)V * sizeof(int));
    int *lv_sz = (int *)calloc((size_t)(N + 1), sizeof(int));
    for (int i = 0; i < V; i++) {
        if (scanf("%d", &rank_of[i]) != 1) return 2;
        lv_sz[rank_of[i]]++;
    }

    /* Verify unimodality and find plateau [p_lo .. p_hi]. */
    int max_d = 0;
    for (int r = 0; r <= N; r++) {
        if (lv_sz[r] > max_d) max_d = lv_sz[r];
    }
    int p_lo = -1, p_hi = -1;
    for (int r = 0; r <= N; r++) {
        if (lv_sz[r] == max_d) {
            if (p_lo < 0) p_lo = r;
            p_hi = r;
        }
    }
    for (int r = 0; r < p_lo; r++) {
        if (lv_sz[r] > lv_sz[r + 1]) {
            fprintf(stderr, "Non-unimodal rising slope at r=%d\n", r);
            return 3;
        }
    }
    for (int r = p_lo; r < p_hi; r++) {
        if (lv_sz[r] != max_d) {
            fprintf(stderr, "Non-unimodal plateau gap at r=%d\n", r);
            return 3;
        }
    }
    for (int r = p_hi; r < N; r++) {
        if (lv_sz[r] < lv_sz[r + 1]) {
            fprintf(stderr, "Non-unimodal falling slope at r=%d\n", r);
            return 3;
        }
    }

    int **lv_nodes = (int **)malloc((size_t)(N + 1) * sizeof(int *));
    int *pos_in_lv = (int *)malloc((size_t)V * sizeof(int));
    int *fill = (int *)calloc((size_t)(N + 1), sizeof(int));
    for (int r = 0; r <= N; r++) {
        lv_nodes[r] = (int *)malloc((size_t)lv_sz[r] * sizeof(int));
    }
    for (int u = 0; u < V; u++) {
        int r = rank_of[u];
        pos_in_lv[u] = fill[r];
        lv_nodes[r][fill[r]++] = u;
    }

    int *eu = (int *)malloc((size_t)E * sizeof(int));
    int *ev = (int *)malloc((size_t)E * sizeof(int));
    uint32_t *ew = (uint32_t *)malloc((size_t)E * sizeof(uint32_t));
    int *out_deg = (int *)calloc((size_t)V, sizeof(int));
    for (int e = 0; e < E; e++) {
        unsigned long long w;
        if (scanf("%d %d %llu", &eu[e], &ev[e], &w) != 3) return 2;
        ew[e] = (uint32_t)(w % P);
        out_deg[eu[e]]++;
    }
    int *out_off = (int *)malloc((size_t)(V + 1) * sizeof(int));
    out_off[0] = 0;
    for (int u = 0; u < V; u++) out_off[u + 1] = out_off[u] + out_deg[u];
    int *adj_v = (int *)malloc((size_t)E * sizeof(int));
    uint32_t *adj_w = (uint32_t *)malloc((size_t)E * sizeof(uint32_t));
    int *cur_off = (int *)malloc((size_t)V * sizeof(int));
    memcpy(cur_off, out_off, (size_t)V * sizeof(int));
    for (int e = 0; e < E; e++) {
        int idx = cur_off[eu[e]]++;
        adj_v[idx] = pos_in_lv[ev[e]];
        adj_w[idx] = ew[e];
    }

    /* Build target list per source level i:
     *   - Always check j = i + 1 (1-step).
     *   - If i < p_lo, find j*(i) = max { q > p_hi : lv_sz[q] >= lv_sz[i] } (if any).
     *   - For every j > p_hi, find i*(j) = min { q < p_lo : lv_sz[q] >= lv_sz[j] } (if any),
     *     and attach j to source i*(j).
     */
    char *need_pair = (char *)calloc((size_t)(N + 1) * (N + 1), sizeof(char));
    for (int i = 0; i < N; i++) {
        need_pair[i * (N + 1) + (i + 1)] = 1;
    }
    for (int i = 0; i < p_lo; i++) {
        int j_star = -1;
        for (int q = N; q > p_hi; q--) {
            if (lv_sz[q] >= lv_sz[i]) {
                j_star = q;
                break;
            }
        }
        if (j_star > i) need_pair[i * (N + 1) + j_star] = 1;
    }
    for (int j = p_hi + 1; j <= N; j++) {
        int i_star = -1;
        for (int q = 0; q < p_lo; q++) {
            if (lv_sz[q] >= lv_sz[j]) {
                i_star = q;
                break;
            }
        }
        if (i_star >= 0 && j > i_star) need_pair[i_star * (N + 1) + j] = 1;
    }

    int fails = 0;
    int queries = 0;
    for (int i = 0; i < N; i++) {
        int j_max = -1;
        for (int j = i + 1; j <= N; j++) {
            if (need_pair[i * (N + 1) + j]) j_max = j;
        }
        if (j_max < 0) continue;
        int di = lv_sz[i];
        uint32_t *cur = (uint32_t *)calloc((size_t)di * di, sizeof(uint32_t));
        for (int k = 0; k < di; k++) cur[(size_t)k * di + k] = 1;
        for (int r = i; r < j_max; r++) {
            int dr = lv_sz[r], dn = lv_sz[r + 1];
            uint32_t *nxt = (uint32_t *)calloc((size_t)dn * di, sizeof(uint32_t));
            for (int col = 0; col < dr; col++) {
                int u = lv_nodes[r][col];
                uint32_t *src = cur + (size_t)col * di;
                for (int idx = out_off[u]; idx < out_off[u + 1]; idx++) {
                    uint32_t *dst = nxt + (size_t)adj_v[idx] * di;
                    uint64_t w = adj_w[idx];
                    if (w == 1) {
                        for (int k = 0; k < di; k++) {
                            uint64_t s = dst[k] + src[k];
                            dst[k] = (uint32_t)(s >= P ? s - P : s);
                        }
                    } else if (w) {
                        for (int k = 0; k < di; k++) {
                            dst[k] = (uint32_t)((dst[k] + w * src[k]) % P);
                        }
                    }
                }
            }
            free(cur);
            cur = nxt;
            int j = r + 1;
            if (need_pair[i * (N + 1) + j]) {
                uint32_t *copy =
                    (uint32_t *)malloc((size_t)dn * di * sizeof(uint32_t));
                memcpy(copy, cur, (size_t)dn * di * sizeof(uint32_t));
                int rk = rank_mod_p(copy, dn, di, P);
                free(copy);
                queries++;
                int exp = di < dn ? di : dn;
                if (rk < exp) {
                    fails++;
                    printf("FAIL %d %d %d %d %d\n", i, j, di, dn, rk);
                }
            }
        }
        free(cur);
    }

    int total_pairs = N * (N + 1) / 2;
    printf(
        "SUMMARY P=%llu queries=%d certified_pairs=%d fails=%d\n",
        (unsigned long long)P, queries, total_pairs, fails
    );
    return fails == 0 ? 0 : 10;
}
