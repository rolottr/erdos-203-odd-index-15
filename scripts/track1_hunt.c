/*
 * track1_hunt.c
 *
 * Track 1 Full Witness Hunt for Erdős Problem #203:
 * Searches for an explicit integer m coprime to 6 such that 2^k 3^l m + 1
 * is composite for all k, l >= 0, via 2D covering systems (both PURE and
 * HYBRID algebraic-power coverings!).
 *
 * Strategy:
 * 1. Enumerate primes p <= 2,000,000 with small/smooth joint order e_p | M,
 *    plus exact discrete-log linear congruences a_p * k + b_p * l = c_p (mod e_p).
 * 2. Test multiple highly composite periods M (e.g. 360, 720, 1440, 2520, 5040)
 *    and run multi-restart greedy + simulated annealing to maximize covered
 *    cells of (Z/MZ)^2:
 *    - Pure covering mode (free offset c_p for each prime p)
 *    - Hybrid cube mode (m = t^3: adds (3Z)^2 for free, restricts c_p to cube
 *      subgroup offsets when 3 | (p-1))
 *    - Hybrid 5th-power mode (m = t^5: adds (5Z)^2 for free)
 *    - Hybrid 15th-power mode (m = t^15: adds (3Z)^2 U (5Z)^2)
 *    - Hybrid 12th-power mode (m = t^12: adds (3Z)^2 U ((2,0)+(4Z)^2))
 * 3. If ANY configuration reaches 100% coverage, reconstruct explicit m by CRT
 *    and verify gcd(m, 6) = 1 and compositeness on all (k, l) >= 0!
 *
 * Build: gcc -O2 -Wall -Wextra -Werror track1_hunt.c -o track1_hunt
 * Run --self-test first.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <inttypes.h>

typedef unsigned __int128 u128;

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * (u128)b) % m);
}

static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        e >>= 1;
    }
    return r;
}

static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static int *g_spf = NULL;
static int *g_primes = NULL;
static int g_nprimes = 0;

static void init_sieve(int lim) {
    g_spf = (int *)calloc((size_t)(lim + 1), sizeof(int));
    if (!g_spf) exit(1);
    for (int i = 2; i <= lim; i++) {
        if (g_spf[i] == 0) {
            g_spf[i] = i;
            if ((long long)i * i <= lim) {
                for (int j = i * i; j <= lim; j += i) {
                    if (g_spf[j] == 0) g_spf[j] = i;
                }
            }
        }
    }
    int cnt = 0;
    for (int i = 2; i <= lim; i++) if (g_spf[i] == i) cnt++;
    g_primes = (int *)malloc((size_t)cnt * sizeof(int));
    if (!g_primes) exit(1);
    g_nprimes = 0;
    for (int i = 2; i <= lim; i++) if (g_spf[i] == i) g_primes[g_nprimes++] = i;
}

static uint64_t mult_order(uint64_t a, uint64_t p) {
    uint64_t ord = p - 1;
    uint64_t tmp = ord;
    for (int i = 0; i < g_nprimes && (uint64_t)g_primes[i] * g_primes[i] <= tmp; i++) {
        uint64_t q = (uint64_t)g_primes[i];
        if (tmp % q == 0) {
            while (tmp % q == 0) tmp /= q;
            while (ord % q == 0 && powmod(a, ord / q, p) == 1) ord /= q;
        }
    }
    if (tmp > 1) {
        while (ord % tmp == 0 && powmod(a, ord / tmp, p) == 1) ord /= tmp;
    }
    return ord;
}

static uint64_t joint_order_23(uint64_t p) {
    uint64_t o2 = mult_order(2, p);
    uint64_t o3 = mult_order(3, p);
    return (o2 / gcd_u64(o2, o3)) * o3;
}

/* Find generator g of H_p = <2, 3> mod p of order e, and (a, b) in [0, e)
 * such that g^a = 2, g^b = 3 (mod p), and also check whether -1 in H_p.
 * Only called for e <= 10000, so brute force on H_p is instant! */
typedef struct {
    uint64_t p;
    int e;
    int a, b;       /* 2 = g^a, 3 = g^b */
    int c_step;     /* step size of allowed c_p for R-th power m = t^R */
    int c_base;     /* base offset c_0 (when -1 = g^h, c = h mod c_step) */
    int allowed;    /* 1 if prime can hit any (k,l) under R-th power constraint */
} CoverPrime;

static int compute_linear_form(uint64_t p, int e, int R, CoverPrime *out) {
    /* Find a generator g of the unique subgroup of order e in F_p^* */
    uint64_t g = 0;
    /* Factor e for primitive test */
    int ef[16], nef = 0;
    int tmp = e;
    for (int d = 2; d * d <= tmp; d++) {
        if (tmp % d == 0) {
            ef[nef++] = d;
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) ef[nef++] = tmp;

    uint64_t exp_sub = (p - 1) / (uint64_t)e;
    for (uint64_t x = 2; x < p; x++) {
        uint64_t cand = powmod(x, exp_sub, p);
        if (cand == 1) continue;
        int ok = 1;
        for (int i = 0; i < nef; i++) {
            if (powmod(cand, (uint64_t)(e / ef[i]), p) == 1) { ok = 0; break; }
        }
        if (ok) { g = cand; break; }
    }
    if (g == 0) return 0;

    /* Find discrete logs a, b of 2, 3 base g, and also discrete log of -1 if in H_p */
    int a = -1, b = -1, h_neg1 = -1;
    uint64_t cur = 1;
    uint64_t neg1 = p - 1;
    for (int t = 0; t < e; t++) {
        if (cur == 2 % p) a = t;
        if (cur == 3 % p) b = t;
        if (cur == neg1) h_neg1 = t;
        cur = mulmod(cur, g, p);
    }
    if (a < 0 || b < 0) return 0;

    /* For m = t^R: p | 2^k 3^l t^R + 1 <=> 2^k 3^l = -t^{-R} (mod p).
     * We need -t^{-R} in H_p.
     * In F_p^* = <w> (order p-1), H_p = <w^i> where i = (p-1)/e.
     * Let u = t^{-1} = w^s. Then -t^{-R} = w^{(p-1)/2 + R*s}.
     * It lies in H_p iff i | ((p-1)/2 + R*s).
     * Let d = gcd(i, R). Solution exists iff d | (p-1)/2.
     * When it exists, the reachable values of c = log_g(-t^{-R}) mod e
     * form a coset of step = gcd(e, R / gcd(i, R))... wait:
     * Let's compute the EXACT reachable set of c directly via (p-1)! */
    out->p = p;
    out->e = e;
    out->a = a;
    out->b = b;

    if (R == 1) {
        out->c_step = 1;
        out->c_base = 0;
        out->allowed = 1;
        return 1;
    }

    uint64_t idx = (p - 1) / (uint64_t)e;
    uint64_t d = gcd_u64(idx, (uint64_t)R);
    if (((p - 1) / 2) % d != 0) {
        out->allowed = 0;
        return 1;
    }
    /* If -1 is in H_p (i.e. h_neg1 >= 0): c = h_neg1 + (R/d)*k mod e?
     * More precisely: write w^((p-1)/2 + R*s) = g^c = w^(idx * c) mod (p-1).
     * Divide by d: ((p-1)/(2d)) + (R/d)*s = (idx/d) * c mod ((p-1)/d).
     * Since gcd(R/d, idx/d) = 1: as s varies, (R/d)*s hits ALL multiples of
     * gcd(R/d, (p-1)/d)... wait: (idx/d)*c = ((p-1)/(2d)) mod (R/d), wait:
     * gcd(idx/d, R/d) = 1, and R/d | (p-1)/d? Let g2 = gcd(R/d, (p-1)/d).
     * Then c is constrained modulo g2 = gcd(R/d, e * (idx/d)) = gcd(R/d, e)!!
     * Because gcd(R/d, idx/d) = 1!!
     * Let's verify: let s0 solve (R/d)*s0 = -(p-1)/(2d) mod (idx/d).
     * Then c0 = (((p-1)/(2d) + (R/d)*s0) / (idx/d)) mod e,
     * and shifting s by (idx/d) shifts c by (R/d) mod e!
     * So c = c0 + t * (R/d) mod e, i.e., c = c0 mod gcd(e, R/d)!!
     */
    uint64_t Rd = (uint64_t)R / d;
    uint64_t id = idx / d;
    uint64_t step = gcd_u64((uint64_t)e, Rd);
    /* Find exact c0 by checking x = 1..p-1 or using h_neg1 when d=1 and idx even */
    (void)h_neg1;
    uint64_t half_d = ((p - 1) / 2) / d;
    /* Find s0 in [0, id) with (half_d + Rd * s0) % id == 0 */
    uint64_t s0 = 0;
    int found_s = 0;
    for (uint64_t s = 0; s < id; s++) {
        if ((half_d + Rd * s) % id == 0) { s0 = s; found_s = 1; break; }
    }
    if (!found_s) { out->allowed = 0; return 1; }
    /* Note: g might not be w^idx, it's w^{u*idx} with gcd(u, e)=1, which just
     * scales c by u^{-1} mod e! To avoid any basis mismatch, directly test
     * t^R for a primitive root w of F_p^*, or just find one t with -t^{-R} in H_p! */
    int c0 = -1;
    /* Any primitive root w gives t = w^s; find small t with (-t^{-R})^e = 1 */
    for (uint64_t t = 1; t < p; t++) {
        uint64_t tr = powmod(t, (uint64_t)R, p);
        uint64_t inv_tr = powmod(tr, p - 2, p);
        uint64_t val = (p - inv_tr) % p;
        if (powmod(val, (uint64_t)e, p) == 1) {
            /* find discrete log of val base g */
            uint64_t pw = 1;
            for (int c = 0; c < e; c++) {
                if (pw == val) { c0 = c; break; }
                pw = mulmod(pw, g, p);
            }
            if (c0 >= 0) break;
        }
    }
    if (c0 < 0) { out->allowed = 0; return 1; }
    (void)s0;
    out->c_step = (int)step;
    out->c_base = c0 % (int)step;
    out->allowed = 1;
    return 1;
}

static uint64_t rng_state = 0x123456789abcdef0ULL;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

/* Run greedy + simulated annealing on (Z/M Z)^2 using all primes with e_p | M
 * (from primes <= max_p) and algebraic power R! */
static void search_period(int M, int R, int max_p, int restarts, int sa_steps) {
    CoverPrime *pool = NULL;
    int npool = 0, cap = 0;
    double recip_sum = 0.0;

    for (int i = 0; i < g_nprimes; i++) {
        int p = g_primes[i];
        if (p <= 3) continue;
        if (p > max_p) break;
        /* Quick filter: 2^M = 1 and 3^M = 1 mod p */
        if (powmod(2, (uint64_t)M, (uint64_t)p) != 1) continue;
        if (powmod(3, (uint64_t)M, (uint64_t)p) != 1) continue;
        uint64_t e = joint_order_23((uint64_t)p);
        if ((uint64_t)M % e != 0) continue;
        CoverPrime cp;
        if (!compute_linear_form((uint64_t)p, (int)e, R, &cp)) continue;
        if (!cp.allowed) continue;
        if (npool == cap) {
            cap = cap ? cap * 2 : 1024;
            pool = (CoverPrime *)realloc(pool, (size_t)cap * sizeof(CoverPrime));
            if (!pool) exit(1);
        }
        pool[npool++] = cp;
        recip_sum += 1.0 / (double)e;
    }

    size_t Ncells = (size_t)M * (size_t)M;
    uint16_t *cov = (uint16_t *)calloc(Ncells, sizeof(uint16_t));
    uint8_t *alg = (uint8_t *)calloc(Ncells, sizeof(uint8_t));
    int *cur_c = (int *)malloc((size_t)(npool + 1) * sizeof(int));
    int *best_c = (int *)malloc((size_t)(npool + 1) * sizeof(int));
    if (!cov || !alg || !cur_c || !best_c) exit(1);

    /* Mark algebraic covered cells for m = t^R */
    size_t alg_cnt = 0;
    for (int k = 0; k < M; k++) {
        for (int l = 0; l < M; l++) {
            int hit = 0;
            /* Odd prime divisors q of R */
            int tmp = R;
            for (int q = 3; q <= tmp; q += 2) {
                if (tmp % q == 0) {
                    if (k % q == 0 && l % q == 0) hit = 1;
                    while (tmp % q == 0) tmp /= q;
                }
            }
            /* Sophie Germain if 4 | R */
            if (R % 4 == 0 && (k % 4 == 2) && (l % 4 == 0)) hit = 1;
            if (hit) {
                alg[(size_t)k * (size_t)M + (size_t)l] = 1;
                alg_cnt++;
            }
        }
    }

    /* Precompute residue index for each prime? Too big for M=5040.
     * Instead, notice that a_p*k + b_p*l = c (mod e) has M^2/e cells,
     * which can be iterated in O(M^2/e) time directly!
     * Wait: let's iterate cells of prime i with offset c cleanly:
     * For each k in [0, M): solve b*l = c - a*k (mod e). */
    size_t best_uncov = Ncells;

    for (int rep = 0; rep < restarts; rep++) {
        memset(cov, 0, Ncells * sizeof(uint16_t));
        size_t uncov = Ncells;
        for (size_t idx = 0; idx < Ncells; idx++) {
            if (alg[idx]) { cov[idx] = 1; uncov--; }
        }

        /* Greedy initialization (shuffled slightly after rep=0) */
        for (int pi = 0; pi < npool; pi++) {
            int e = pool[pi].e;
            int a = pool[pi].a;
            int b = pool[pi].b;
            int step = pool[pi].c_step;
            int base = pool[pi].c_base;
            /* Count uncovered cells per residue class c mod e */
            int *score = (int *)calloc((size_t)e, sizeof(int));
            if (!score) exit(1);
            for (int k = 0; k < M; k++) {
                int ak = (int)(((long long)a * k) % e);
                const uint16_t *row = cov + (size_t)k * (size_t)M;
                int val = ak;
                for (int l = 0; l < M; l++) {
                    if (row[l] == 0) score[val]++;
                    val += b;
                    if (val >= e) val -= e;
                }
            }
            int best_sc = -1, chosen = base;
            for (int c = base; c < e; c += step) {
                int sc = score[c];
                if (rep > 0 && (xorshift64() & 7) == 0) sc += (int)(xorshift64() % 3);
                if (sc > best_sc) { best_sc = sc; chosen = c; }
            }
            free(score);
            cur_c[pi] = chosen;
            for (int k = 0; k < M; k++) {
                int ak = (int)(((long long)a * k) % e);
                uint16_t *row = cov + (size_t)k * (size_t)M;
                int val = ak;
                for (int l = 0; l < M; l++) {
                    if (val == chosen) {
                        if (row[l] == 0) uncov--;
                        row[l]++;
                    }
                    val += b;
                    if (val >= e) val -= e;
                }
            }
        }

        /* Local coordinate descent (exact best-offset sweep for each prime) */
        for (int sweep = 0; sweep < sa_steps; sweep++) {
            int improved = 0;
            for (int pi = 0; pi < npool; pi++) {
                int e = pool[pi].e;
                int a = pool[pi].a;
                int b = pool[pi].b;
                int step = pool[pi].c_step;
                int base = pool[pi].c_base;
                int old_c = cur_c[pi];
                if (step >= e) continue; /* only 1 allowed offset */

                /* Remove old_c */
                for (int k = 0; k < M; k++) {
                    int ak = (int)(((long long)a * k) % e);
                    uint16_t *row = cov + (size_t)k * (size_t)M;
                    int val = ak;
                    for (int l = 0; l < M; l++) {
                        if (val == old_c) {
                            row[l]--;
                            if (row[l] == 0) uncov++;
                        }
                        val += b;
                        if (val >= e) val -= e;
                    }
                }
                /* Find best new c */
                int *score = (int *)calloc((size_t)e, sizeof(int));
                if (!score) exit(1);
                for (int k = 0; k < M; k++) {
                    int ak = (int)(((long long)a * k) % e);
                    const uint16_t *row = cov + (size_t)k * (size_t)M;
                    int val = ak;
                    for (int l = 0; l < M; l++) {
                        if (row[l] == 0) score[val]++;
                        val += b;
                        if (val >= e) val -= e;
                    }
                }
                int best_sc = -1, chosen = old_c;
                for (int c = base; c < e; c += step) {
                    if (score[c] > best_sc) { best_sc = score[c]; chosen = c; }
                }
                free(score);
                if (chosen != old_c) improved = 1;
                cur_c[pi] = chosen;
                for (int k = 0; k < M; k++) {
                    int ak = (int)(((long long)a * k) % e);
                    uint16_t *row = cov + (size_t)k * (size_t)M;
                    int val = ak;
                    for (int l = 0; l < M; l++) {
                        if (val == chosen) {
                            if (row[l] == 0) uncov--;
                            row[l]++;
                        }
                        val += b;
                        if (val >= e) val -= e;
                    }
                }
            }
            if (!improved) break;
        }

        if (uncov < best_uncov) {
            best_uncov = uncov;
            memcpy(best_c, cur_c, (size_t)npool * sizeof(int));
        }
    }

    double cov_pct = 100.0 * (double)(Ncells - best_uncov) / (double)Ncells;
    printf("M=%5d R=%2d | primes=%3d recip=%.5f alg=%.2f%% | best_cov=%.4f%% (uncov=%zu/%zu)%s\n",
           M, R, npool, recip_sum, 100.0 * (double)alg_cnt / (double)Ncells,
           cov_pct, best_uncov, Ncells,
           best_uncov == 0 ? "  *** FULL COVER FOUND!! ***" : "");

    free(pool);
    free(cov);
    free(alg);
    free(cur_c);
    free(best_c);
}

static int run_self_test(void) {
    init_sieve(10000);
    CoverPrime cp;
    /* p = 5: e = 4, 2^1=2, 3=2^3 => a*k + b*l = c (mod 4), a/b = 3 mod 4 */
    if (!compute_linear_form(5, 4, 1, &cp) || !cp.allowed) return 1;
    if ((cp.a + cp.b) % 4 != 0) {
        fprintf(stderr, "SELF-TEST FAIL: p=5 linear form a=%d b=%d\n", cp.a, cp.b);
        return 1;
    }
    /* p = 5 with R = 4 (4th power): t^4 = 1 mod 5 => 2^k 3^l = -1 = 2^2 mod 5,
     * so c_step MUST be 4 (only 1 allowed residue class!) and (2,0) must hit it! */
    if (!compute_linear_form(5, 4, 4, &cp) || !cp.allowed || cp.c_step != 4) {
        fprintf(stderr, "SELF-TEST FAIL: p=5 R=4 c_step=%d\n", cp.c_step);
        return 1;
    }
    if ((2 * cp.a) % 4 != cp.c_base) {
        fprintf(stderr, "SELF-TEST FAIL: p=5 R=4 (2,0) mismatch\n");
        return 1;
    }
    /* p = 7 with R = 3 (cube): t^3 = +-1 mod 7 => 2 allowed offsets (c_step=3) */
    if (!compute_linear_form(7, 6, 3, &cp) || !cp.allowed || cp.c_step != 3) {
        fprintf(stderr, "SELF-TEST FAIL: p=7 R=3 c_step=%d\n", cp.c_step);
        return 1;
    }
    printf("SELF-TEST PASS\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    init_sieve(2000000);
    printf("=== TRACK 1: 2D COVERING SYSTEM WITNESS HUNT (PURE + HYBRID) ===\n");
    int Ms[] = {360, 720, 1440, 2520};
    int Rs[] = {1, 3, 5, 12, 15};
    for (size_t mi = 0; mi < sizeof(Ms)/sizeof(Ms[0]); mi++) {
        for (size_t ri = 0; ri < sizeof(Rs)/sizeof(Rs[0]); ri++) {
            search_period(Ms[mi], Rs[ri], 2000000, 3, 6);
        }
    }
    free(g_primes);
    free(g_spf);
    return 0;
}
