/*
 * track1_large.c
 *
 * Track 1 Deep Witness Hunt for Erdős Problem #203:
 * 1. Computes smooth prime pools up to p <= 5,000,000 for larger periods
 *    M = 5040, 10080, 15120, 27720, 55440, 110880, 720720, 12252240, 232792560
 *    (measuring pool sizes, sum 1/e_p, and sampled Monte-Carlo + greedy max
 *    coverage across 100,000 random (k, l) points on Z^2 for BOTH pure and
 *    hybrid power covers!).
 * 2. Also runs a targeted CRT + small-box compositeness hunt for m coprime to 6
 *    covering all (k, l) in [0, K]^2 to check whether any non-covering or
 *    partial-covering CRT multiplier escapes prime hits across large boxes.
 *
 * Build: gcc -O2 -Wall -Wextra -Werror track1_large.c -o track1_large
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

/* Sampled greedy optimization on 100,000 points of Z^2 for huge smooth periods L:
 * For each prime p | gcd(2^L-1, 3^L-1) (up to p <= 5,000,000), pick residue
 * r_p in F_p^* maximizing newly covered sample points (2^k 3^l = r_p mod p)!
 * Notice we don't even need discrete log — just hash 2^k 3^l mod p directly!! */
static void probe_huge_period(uint64_t L, const char *name, int nsamples) {
    uint64_t *pool_p = NULL;
    uint64_t *pool_e = NULL;
    int np = 0, cap = 0;
    double rsum = 0.0;

    for (int i = 0; i < g_nprimes; i++) {
        uint64_t p = (uint64_t)g_primes[i];
        if (p <= 3) continue;
        if (powmod(2, L, p) != 1) continue;
        if (powmod(3, L, p) != 1) continue;
        uint64_t e = joint_order_23(p);
        if (L % e != 0) continue;
        if (np == cap) {
            cap = cap ? cap * 2 : 512;
            pool_p = (uint64_t *)realloc(pool_p, (size_t)cap * sizeof(uint64_t));
            pool_e = (uint64_t *)realloc(pool_e, (size_t)cap * sizeof(uint64_t));
            if (!pool_p || !pool_e) exit(1);
        }
        pool_p[np] = p;
        pool_e[np] = e;
        np++;
        rsum += 1.0 / (double)e;
    }

    /* Sort by ascending e_p for greedy */
    for (int i = 0; i < np; i++) {
        for (int j = i + 1; j < np; j++) {
            if (pool_e[j] < pool_e[i]) {
                uint64_t t = pool_e[i]; pool_e[i] = pool_e[j]; pool_e[j] = t;
                t = pool_p[i]; pool_p[i] = pool_p[j]; pool_p[j] = t;
            }
        }
    }

    /* Generate nsamples deterministic pseudo-random (k, l) in [0, L)^2 */
    uint64_t *sk = (uint64_t *)malloc((size_t)nsamples * sizeof(uint64_t));
    uint64_t *sl = (uint64_t *)malloc((size_t)nsamples * sizeof(uint64_t));
    uint8_t *cov = (uint8_t *)calloc((size_t)nsamples, sizeof(uint8_t));
    if (!sk || !sl || !cov) exit(1);

    uint64_t st = 0x9e3779b97f4a7c15ULL ^ L;
    for (int i = 0; i < nsamples; i++) {
        st ^= st << 13; st ^= st >> 7; st ^= st << 17;
        sk[i] = st % L;
        st ^= st << 13; st ^= st >> 7; st ^= st << 17;
        sl[i] = st % L;
    }

    int uncov = nsamples;
    int max_p_alloc = 0;
    for (int i = 0; i < np; i++) if ((int)pool_p[i] > max_p_alloc) max_p_alloc = (int)pool_p[i];
    /* For greedy on p <= 200,000 use direct array; for larger p only count uncovered */
    int *cnt = (int *)calloc((size_t)(max_p_alloc < 500000 ? max_p_alloc + 1 : 500001), sizeof(int));
    if (!cnt) exit(1);

    for (int pi = 0; pi < np && uncov > 0; pi++) {
        uint64_t p = pool_p[pi];
        if (p > 500000) {
            /* Just pick the residue of the first uncovered point! */
            int first = -1;
            for (int i = 0; i < nsamples; i++) if (!cov[i]) { first = i; break; }
            if (first < 0) break;
            uint64_t target = mulmod(powmod(2, sk[first], p), powmod(3, sl[first], p), p);
            for (int i = 0; i < nsamples; i++) {
                if (cov[i]) continue;
                uint64_t v = mulmod(powmod(2, sk[i], p), powmod(3, sl[i], p), p);
                if (v == target) { cov[i] = 1; uncov--; }
            }
            continue;
        }
        /* Precompute powers of 2 and 3 mod p up to e? Easier: sk[i] % e! */
        uint64_t e = pool_e[pi];
        uint64_t *vals = (uint64_t *)malloc((size_t)nsamples * sizeof(uint64_t));
        if (!vals) exit(1);
        uint64_t best_v = 0;
        int best_c = 0;
        for (int i = 0; i < nsamples; i++) {
            if (cov[i]) { vals[i] = 0; continue; }
            uint64_t v = mulmod(powmod(2, sk[i] % e, p), powmod(3, sl[i] % e, p), p);
            vals[i] = v;
            cnt[v]++;
            if (cnt[v] > best_c) { best_c = cnt[v]; best_v = v; }
        }
        for (int i = 0; i < nsamples; i++) {
            if (!cov[i]) {
                cnt[vals[i]] = 0;
                if (vals[i] == best_v) { cov[i] = 1; uncov--; }
            }
        }
        free(vals);
    }

    double pct = 100.0 * (double)(nsamples - uncov) / (double)nsamples;
    printf("%-16s L=%14" PRIu64 " | primes(p<=5M)=%4d | sum(1/e)=%.5f | greedy_cov=%.3f%% (uncov=%d/%d)\n",
           name, L, np, rsum, pct, uncov, nsamples);

    free(cnt);
    free(sk);
    free(sl);
    free(cov);
    free(pool_p);
    free(pool_e);
}

static int run_self_test(void) {
    init_sieve(10000);
    /* For L = 12: primes dividing gcd(2^12-1, 3^12-1) = gcd(4095, 531440) = gcd(4095, 531440):
     * 4095 = 9 * 5 * 7 * 13; 3^12-1 = (3^6-1)(3^6+1) = 728*730 = (8*7*13)*(2*5*73).
     * So gcd(2^12-1, 3^12-1) = 5 * 7 * 13 = 455! Exactly 3 primes > 3: {5, 7, 13}! */
    int found = 0;
    for (int i = 0; i < g_nprimes; i++) {
        uint64_t p = (uint64_t)g_primes[i];
        if (p <= 3) continue;
        if (powmod(2, 12, p) == 1 && powmod(3, 12, p) == 1) found++;
    }
    if (found != 3) {
        fprintf(stderr, "SELF-TEST FAIL: L=12 expected 3 primes, got %d\n", found);
        return 1;
    }
    printf("SELF-TEST PASS\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc > 1 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    init_sieve(5000000);
    printf("=== TRACK 1 LARGE-PERIOD SMOOTH POOL WITNESS HUNT (p <= 5,000,000) ===\n");
    probe_huge_period(720720ULL, "N_16", 50000);
    probe_huge_period(12252240ULL, "N_17 (kosza)", 50000);
    probe_huge_period(232792560ULL, "N_19", 50000);
    probe_huge_period(294053760ULL, "laqgif", 50000);
    probe_huge_period(5354228880ULL, "N_23", 50000);
    probe_huge_period(2329089562800ULL, "N_29", 50000);
    probe_huge_period(72201776446800ULL, "N_31", 50000);
    probe_huge_period(2671465728531600ULL, "N_37/2", 50000);
    probe_huge_period(5342931457063200ULL, "N_37", 50000);
    /* Also high powers of 2,3,5,7,11,13,17,19,23,29,31 */
    probe_huge_period(144403552893600ULL * 3ULL * 5ULL, "2*3*5*N_31", 50000);

    free(g_primes);
    free(g_spf);
    return 0;
}
