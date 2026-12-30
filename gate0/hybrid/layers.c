#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAX 1000000
#define UNIT INT64_C(1000000000000000)
typedef int64_t I;
typedef __int128 W;
typedef struct {
    int p, d, k, a, b, t, nfactors, odd5;
} Row;
static int factor[MAX + 1], next[MAX + 1], head[MAX + 1], count[MAX + 1];
static int dval[MAX + 1], omega[MAX + 1];
static Row rows[100000];
static int gcd(int a, int b) {
    while (b) {
        int z = a % b;
        a = b;
        b = z;
    }
    return a;
}
static int power(I x, int e, int p) {
    I r = 1;
    for (; e; e >>= 1, x = x * x % p)
        if (e & 1)
            r = r * x % p;
    return (int)r;
}
static int order(int p) {
    int d = p - 1;
    for (int n = d; n > 1;) {
        int r = factor[n];
        while (n % r == 0)
            n /= r;
        while (d % r == 0 && power(2, d / r, p) == 1 && power(3, d / r, p) == 1)
            d /= r;
    }
    return d;
}
static int join(int a, int k, int x, int s) {
    I b = a;
    while (b % s != x)
        b += k;
    return (int)b;
}
/* Primitive local logs, joined by CRT away from the top prime q. */
static Row character(int p, int q, int d) {
    Row z = {p, d, 1, 0, 0, 0, 0, 0};
    for (int n = d; n > 1;) {
        int r = factor[n], s = 1;
        while (n % r == 0) {
            s *= r;
            n /= r;
        }
        int u = power(2, d / s, p), v = power(3, d / s, p);
        int flip = power(u, s / r, p) == 1;
        if (flip) {
            int tmp = u;
            u = v;
            v = tmp;
        }
        I val = 1;
        int j = 0;
        while (val != v && j < s) {
            val = val * u % p;
            j++;
        }
        if (j >= s)
            exit(21);
        if (r == q) {
            z.t = flip ? r + j % r : j % r;
            continue;
        }
        z.a = join(z.a, z.k, flip ? j : 1, s);
        z.b = join(z.b, z.k, flip ? 1 : j, s);
        z.k *= s;
        if (r >= 5)
            z.nfactors++;
    }
    z.odd5 = z.k % 2 || ((z.a + z.b) & 1);
    return z;
}
static I ceildiv(W x, W y) { return (I)((x + y - 1) / y); }
/* Upward-rounded price per ordered pair of active rows. */
static I price(int q, int m, int transverse) {
    I c = 0;
    for (I i = 2; i <= m; i++) {
        I num = 5 * (q * i + 1 - transverse * (i - 1)) - 2 * (I)q * q;
        if (num > 0) {
            I v = ceildiv((W)UNIT * num, 3 * i * (i - 1));
            if (v > c)
                c = v;
        }
    }
    return c;
}
#define L 144
static const int core[5] = {5, 7, 13, 17, 19};
static int pos[5][L * L], reps[5][20], nr[5], pr[100][L * L], ds[100], hs[100];
static int mod3[L * L], mod4[L * L];
static int bins[L][10][17];
static void tally(int i, int r) {
    int a = mod3[i], b = mod4[i];
    bins[r][a][b]++;
    bins[r][9][b]++;
    bins[r][a][16]++;
    bins[r][9][16]++;
}
static int retained(int r, int u, int v) {
    int n = bins[r][9][16];
    if (u < 9)
        n -= bins[r][u][16];
    if (v < 16)
        n -= bins[r][9][v];
    if (u < 9 && v < 16)
        n += bins[r][u][v];
    return n;
}
/* Intersect core cosets exactly. For every other base prime maximize its
   projected intersection separately, retaining the full 144-square. */
static void base(void) {
    int tail = 0;
    for (int q = 2; q <= 3; q++)
        for (int p = head[q]; p; p = next[p])
            if (p > 19) {
                if (tail >= 100)
                    exit(6);
                int d = dval[p], h = gcd(d, L);
                ds[tail] = d;
                hs[tail] = h;
                int a = power(2, d / h, p), b = power(3, d / h, p), names[L], num = 0;
                for (int i = 0; i < L * L; i++) {
                    int t = (I)power(a, i / L, p) * power(b, i % L, p) % p;
                    int j = 0;
                    while (j < num && names[j] != t)
                        j++;
                    if (j == num) {
                        if (num == h)
                            exit(7);
                        names[num++] = t;
                    }
                    pr[tail][i] = j;
                }
                if (num != h)
                    exit(8);
                tail++;
            }
    for (int i = 0; i < L * L; i++) {
        mod3[i] = (i / L) % 3 * 3 + i % 3;
        mod4[i] = (i / L) % 4 * 4 + i % 4;
    }
    for (int j = 0; j < 5; j++) {
        int p = core[j], sub[20] = {0}, seen[20] = {0};
        if (L % dval[p])
            exit(9);
        for (int i = 0; i < L * L; i++) {
            int u = power(2, i / L, p) * power(3, i % L, p) % p;
            pos[j][i] = u;
            int ok = 1;
            for (int t = 0; t < j; t++)
                if (pos[t][i] != 1)
                    ok = 0;
            if (ok)
                sub[u] = 1;
        }
        for (int i = 0; i < L * L; i++) {
            int u = pos[j][i];
            if (seen[u])
                continue;
            reps[j][nr[j]++] = u;
            for (int v = 1; v < p; v++)
                if (sub[v])
                    seen[u * v % p] = 1;
        }
    }
    I low[4] = {UNIT, UNIT, UNIT, UNIT};
    int cases = 1;
    for (int j = 0; j < 5; j++)
        cases *= nr[j];
    for (int t = 0; t < cases; t++) {
        int sel[5], points[L * L], size = 0, temp = t;
        for (int j = 0; j < 5; j++) {
            sel[j] = reps[j][temp % nr[j]];
            temp /= nr[j];
        }
        for (int i = 0; i < L * L; i++) {
            int good = 1;
            for (int j = 0; j < 5; j++)
                if (pos[j][i] == sel[j])
                    good = 0;
            if (good)
                points[size++] = i;
        }
        I kept[10][17];
        for (int j = -1; j < tail; j++) {
            memset(bins, 0, sizeof(bins));
            for (int x = 0; x < size; x++) {
                int i = points[x];
                tally(i, j < 0 ? 0 : pr[j][i]);
            }
            for (int u = 0; u <= 9; u++)
                for (int v = 0; v <= 16; v++) {
                    if (j < 0) {
                        kept[u][v] = (I)((W)UNIT * retained(0, u, v) / (L * L));
                        continue;
                    }
                    int best = 0;
                    for (int r = 0; r < hs[j]; r++) {
                        int n = retained(r, u, v);
                        if (n > best)
                            best = n;
                    }
                    kept[u][v] -= ceildiv((W)UNIT * best * hs[j], (W)L * L * ds[j]);
                }
        }
        for (int u = 0; u <= 9; u++)
            for (int v = 0; v <= 16; v++) {
                if (u == 9 && v != 16)
                    continue;
                int id = u == 9 ? 0 : (v == 16 ? 1 : 2);
                if (kept[u][v] < low[id])
                    low[id] = kept[u][v];
                if (u < 9 && v == 16) {
                    int possible = 1;
                    for (int j = 0; j < 5; j++) {
                        int p = core[j];
                        if ((p - 1) % 3)
                            continue;
                        int r = power(2, u / 3, p) * power(3, u % 3, p) % p;
                        if (power(r, (p - 1) / 3, p) != power(sel[j], (p - 1) / 3, p))
                            possible = 0;
                    }
                    if (possible && kept[u][v] < low[3])
                        low[3] = kept[u][v];
                }
            }
    }
    printf("core %d %d %" PRId64 " %" PRId64 " %" PRId64 " %" PRId64 "\n", cases, tail,
           low[0], low[1], low[2], low[3]);
}
int main(void) {
    const int N = MAX;
    int total = 0;
    for (int i = 2; i <= N; i++)
        if (!factor[i]) {
            for (int j = i; j <= N; j += i)
                factor[j] = i;
            if (i < 5)
                continue;
            int d = dval[i] = order(i), q = factor[d];
            next[i] = head[q];
            head[q] = i;
            count[q]++;
            total++;
        }
    base();
    I sum = 0;
    I t5[12] = {1}, t3[12] = {1};
    for (int i = 1; i <= 11; i++) {
        t5[i] = t5[i - 1] * 5;
        t3[i] = t3[i - 1] * 3;
    }
    for (int i = 2; i <= N; i++) {
        int j = i / factor[i];
        omega[i] = omega[j] + (factor[i] >= 5 && factor[i] != factor[j]);
    }
    /* A layer that cannot reach the loss threshold needs no characters. */
    for (int q = 5; q <= N; q++)
        if (count[q] && 5 * ((I)count[q] * q + 1) > 2 * (I)q * q) {
            if (q >= 2000 || count[q] > 100000)
                return 4;
            int m = 0;
            for (int p = head[q]; p; p = next[p])
                rows[m++] = character(p, q, dval[p]);
            I A = price(q, m, 0), B = price(q, m, 1), cost = 0;
            for (int i = 0; i < m; i++)
                for (int j = 0; j < i; j++) {
                    Row u = rows[i], v = rows[j];
                    int h = gcd(u.k, v.k);
                    I det = (I)u.a * v.b - (I)u.b * v.a;
                    int g = gcd(h, (int)(llabs(det) % h));
                    int eta = u.odd5 && v.odd5 && ((h / g) & 1) ? 3 : 4;
                    int ell = u.nfactors + v.nfactors - omega[h];
                    if (ell < 0 || ell > 10)
                        return 11;
                    I c = (u.t != v.t && u.d / u.k == q && v.d / v.k == q) ? B : A;
                    W num = (W)c * g * t5[ell] * eta;
                    W den = (W)2 * u.d * v.d * t3[ell];
                    if (num > den * UNIT)
                        return 12;
                    cost += ceildiv(num, den);
                    if (cost > UNIT)
                        return 13;
                }
            printf("%d %d %" PRId64 "\n", q, m, cost);
            sum += cost;
            if (sum > UNIT)
                return 14;
        }
    for (int q = 2; q <= 3; q++)
        for (int p = head[q]; p; p = next[p])
            printf("base %d %d\n", p, dval[p]);
    printf("total %d %" PRId64 "\n", total, sum);
}
