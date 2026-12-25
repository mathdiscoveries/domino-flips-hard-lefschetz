#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Fast single-threaded exact rank of U_w^{j-i}: V_i -> V_j mod P.
 *
 * Input graph format (stdin):
 *   num_tilings height num_edges
 *   rank[0] ... rank[num_tilings-1]
 *   u v weight   (repeated num_edges times)
 *
 * CLI options (every long option has a single-letter alias; -h prints help):
 *   -p, --prime PRIME   Odd prime modulus (3 <= PRIME < 2^32)
 *   -m, --mode MODE     hl | step | sym | all
 *   -h, --help          Show usage and exit 0
 *
 * Modes:
 *   hl   : symmetric Hard Lefschetz U^{N-2i}: V_i -> V_{N-i} (requires |V_i| == |V_{N-i}|)
 *   sym  : symmetric-index pairs U^{N-2i}: V_i -> V_{N-i} (full rank min(|V_i|, |V_{N-i}|))
 *   step : all 1-step (r -> r+1) and 2-step (r -> r+2) pairs (full rank min)
 *   all  : ALL pairs U^{j-i}: V_i -> V_j for 0 <= i < j <= N (full rank min)
 */

static void print_usage(const char *prog) {
    printf(
        "Usage: %s -p PRIME -m MODE\n"
        "Options:\n"
        "  -p, --prime PRIME  Prime modulus (required)\n"
        "  -m, --mode MODE    Mode: hl, sym, step, or all (required)\n"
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
            uint32_t *r1 = mat + (size_t)rk * ncols;
            uint32_t *r2 = mat + (size_t)piv * ncols;
            for (int c = col; c < ncols; c++) {
                uint32_t tmp = r1[c];
                r1[c] = r2[c];
                r2[c] = tmp;
            }
        }
        uint32_t *prow = mat + (size_t)rk * ncols;
        uint64_t inv = mod_pow(prow[col], p - 2, p);
        if (inv != 1) {
            for (int c = col; c < ncols; c++) {
                prow[c] = (uint32_t)((prow[c] * inv) % p);
            }
        }
        for (int r = rk + 1; r < nrows; r++) {
            uint32_t *row = mat + (size_t)r * ncols;
            uint64_t f = row[col];
            if (!f) continue;
            uint64_t mf = p - f;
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
    const char *mode = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_usage(argv[0]);
            return 0;
        } else if ((strcmp(argv[i], "-p") == 0 || strcmp(argv[i], "--prime") == 0) &&
                   i + 1 < argc) {
            P = strtoull(argv[++i], NULL, 10);
        } else if ((strcmp(argv[i], "-m") == 0 || strcmp(argv[i], "--mode") == 0) &&
                   i + 1 < argc) {
            mode = argv[++i];
        } else {
            fprintf(stderr, "Unknown or incomplete argument: %s\n", argv[i]);
            print_usage(argv[0]);
            return 1;
        }
    }
    if (P < 3 || P >= (1ULL << 32) || mode == NULL) {
        fprintf(
            stderr,
            "Both -p/--prime (3 <= P < 2^32) and -m/--mode are required.\n"
        );
        print_usage(argv[0]);
        return 1;
    }
    if (strcmp(mode, "hl") != 0 && strcmp(mode, "sym") != 0 &&
        strcmp(mode, "step") != 0 && strcmp(mode, "all") != 0) {
        fprintf(stderr, "Invalid mode: %s\n", mode);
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

    int fails = 0;
    int checked = 0;
    if (strcmp(mode, "hl") == 0 || strcmp(mode, "sym") == 0) {
        int require_eq = (strcmp(mode, "hl") == 0);
        for (int i = 0; i < (N + 1) / 2; i++) {
            int j = N - i;
            if (j <= i) continue;
            int di = lv_sz[i], dj = lv_sz[j];
            uint32_t *cur = (uint32_t *)calloc((size_t)di * di, sizeof(uint32_t));
            for (int k = 0; k < di; k++) cur[(size_t)k * di + k] = 1;
            for (int r = i; r < j; r++) {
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
            }
            int rk = rank_mod_p(cur, dj, di, P);
            free(cur);
            checked++;
            int exp = di < dj ? di : dj;
            if (rk < exp || (require_eq && di != dj)) {
                fails++;
                printf("FAIL %d %d %d %d %d\n", i, j, di, dj, rk);
            }
        }
    } else if (strcmp(mode, "step") == 0 || strcmp(mode, "all") == 0) {
        int is_step = (strcmp(mode, "step") == 0);
        for (int i = 0; i < N; i++) {
            int j_max = is_step ? ((i + 2 <= N) ? (i + 2) : N) : N;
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
                        for (int k = 0; k < di; k++) {
                            dst[k] = (uint32_t)((dst[k] + w * src[k]) % P);
                        }
                    }
                }
                free(cur);
                cur = nxt;
                uint32_t *copy = (uint32_t *)malloc((size_t)dn * di * sizeof(uint32_t));
                memcpy(copy, cur, (size_t)dn * di * sizeof(uint32_t));
                int rk = rank_mod_p(copy, dn, di, P);
                free(copy);
                checked++;
                int exp = di < dn ? di : dn;
                if (rk < exp) {
                    fails++;
                    printf("FAIL %d %d %d %d %d\n", i, r + 1, di, dn, rk);
                }
            }
            free(cur);
        }
    }
    printf("SUMMARY P=%llu mode=%s checked=%d fails=%d\n",
           (unsigned long long)P, mode, checked, fails);
    return fails == 0 ? 0 : 10;
}
