/* Independent check of the binary edit-metric bound E_2(12,5) <= 16.
 * Written from scratch, separately from ../binary-edit (no code shared).
 *
 * Words: binary strings of length N (default 12), word w has first symbol
 * at bit N-1 and last symbol at bit 0. Distance: unit-cost Levenshtein
 * (insertion, deletion, substitution), computed by dynamic programming.
 *
 * Reduction (different from both searches in ../binary-edit):
 *   Let C be a code of size T with minimum distance >= 5. Split it four ways:
 *   first symbol 0/1 and last symbol 0/1. Let a be the largest of the four
 *   class sizes. Complement (swap 0/1) and reversal both preserve distance,
 *   so we may assume the first-symbol-0 class is a largest one: it has exactly
 *   a words, the first-symbol-1 class has b = T - a words, and the
 *   last-symbol-0 and last-symbol-1 classes each have at most a words.
 *   Since the first-0 class and first-1 class together hold T words, a >= T/2.
 *   For each a we enumerate every a-clique A among first-0 words (each exactly
 *   once), compute Q = first-1 words compatible with all of A, and search Q for
 *   a b-clique B whose last-symbol counts respect the caps above.
 *   If for some a there is no a-clique at all, no larger a is possible.
 *
 * Build: cc -O3 -pthread -DN=12 indep12.c -o indep12
 * Usage: ./indep12 selftest
 *        ./indep12 check < codefile        (one word per line, 0/1 characters)
 *        ./indep12 complete T < codefile
 *        ./indep12 run T threads [amin [amax]]  (1..64 threads)
 * Input files contain exactly N bits per line. LF and CRLF are supported.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <pthread.h>
#include <time.h>

#ifndef N
#define N 12
#endif
#if N < 7 || N > 12
#error "This verifier supports word lengths 7 through 12"
#endif
#define MAX_THREADS 64
#define D 5
#define W (1 << N)
#define H (W / 2)
#define HW (H / 64)
typedef uint64_t u64;

static u64 N0[W][HW];   /* N0[w]: compatible words among first-0 words (bit index = word)      */
static u64 N1[W][HW];   /* N1[w]: compatible words among first-1 words (bit index = word - H)  */
static u64 SUF0[HW];    /* first-1 words ending in 0, as bits over (word - H)                  */

static inline int sym(int w, int len, int i) { return (w >> (len - 1 - i)) & 1; }

static int lev(int x, int lx, int y, int ly) {
    int dp[N + 2][N + 2];
    for (int i = 0; i <= lx; i++) dp[i][0] = i;
    for (int j = 0; j <= ly; j++) dp[0][j] = j;
    for (int i = 1; i <= lx; i++)
        for (int j = 1; j <= ly; j++) {
            int best = dp[i - 1][j - 1] + (sym(x, lx, i - 1) != sym(y, ly, j - 1));
            if (dp[i - 1][j] + 1 < best) best = dp[i - 1][j] + 1;
            if (dp[i][j - 1] + 1 < best) best = dp[i][j - 1] + 1;
            dp[i][j] = best;
        }
    return dp[lx][ly];
}
static int rev(int w) { int r = 0; for (int i = 0; i < N; i++) r |= ((w >> i) & 1) << (N - 1 - i); return r; }
static inline void setb(u64 *b, int i) { b[i >> 6] |= (u64)1 << (i & 63); }
static inline void clrb(u64 *b, int i) { b[i >> 6] &= ~((u64)1 << (i & 63)); }
static inline int getb(const u64 *b, int i) { return (b[i >> 6] >> (i & 63)) & 1; }
static inline int imin(int x, int y) { return x < y ? x : y; }

static long long conflicts;
static void build(void) {
    memset(N0, 0, sizeof N0); memset(N1, 0, sizeof N1); conflicts = 0;
    for (int u = 0; u < W; u++)
        for (int v = u + 1; v < W; v++) {
            if (lev(u, N, v, N) >= D) {
                if (v < H) setb(N0[u], v); else setb(N1[u], v - H);
                if (u < H) setb(N0[v], u); else setb(N1[v], u - H);
            } else conflicts++;
        }
    memset(SUF0, 0, sizeof SUF0);
    for (int w = H; w < W; w++) if (!(w & 1)) setb(SUF0, w - H);
}

/* ---------- greedy colouring (each colour class is an independent set) ---------- */
static int colourA(const u64 *P, int *ord, int *col) {         /* over first-0 words, graph N0 */
    u64 U[HW]; memcpy(U, P, sizeof U);
    int L = 0, c = 0;
    for (;;) {
        int any = 0; for (int k = 0; k < HW; k++) if (U[k]) { any = 1; break; }
        if (!any) break;
        c++;
        u64 R[HW]; memcpy(R, U, sizeof R);
        for (int k = 0; k < HW; k++)
            while (R[k]) {
                int v = k * 64 + __builtin_ctzll(R[k]);
                clrb(R, v); clrb(U, v);
                for (int j = k; j < HW; j++) R[j] &= ~N0[v][j];
                ord[L] = v; col[L] = c; L++;
            }
    }
    return L;
}

typedef struct {
    int a, b;
    long long cliques, sumQ, enough, capok, completions, nodesA, nodesB;
    int solA[H], solB[H];  /* at most H distinct vertices in each half */
    int verts[H];
    u64 (*ladj)[HW];
    u64 L0[HW];
} Ctx;

static int colourL(Ctx *c, const u64 *P, int lw, int *ord, int *col) {
    u64 U[HW]; memcpy(U, P, sizeof(u64) * lw);
    int L = 0, cc = 0;
    for (;;) {
        int any = 0; for (int k = 0; k < lw; k++) if (U[k]) { any = 1; break; }
        if (!any) break;
        cc++;
        u64 R[HW]; memcpy(R, U, sizeof(u64) * lw);
        for (int k = 0; k < lw; k++)
            while (R[k]) {
                int v = k * 64 + __builtin_ctzll(R[k]);
                clrb(R, v); clrb(U, v);
                for (int j = k; j < lw; j++) R[j] &= ~c->ladj[v][j];
                ord[L] = v; col[L] = cc; L++;
            }
    }
    return L;
}

/* Is there a clique of size need inside P (local indices) with at most c0 words ending in 0
 * and at most c1 words ending in 1? */
static int searchB(Ctx *c, u64 *P, int need, int c0, int c1, int lw, int depth) {
    c->nodesB++;
    if (need == 0) return 1;
    int p0 = 0, p1 = 0;
    for (int k = 0; k < lw; k++) {
        if (c0 == 0) P[k] &= ~c->L0[k];
        if (c1 == 0) P[k] &= c->L0[k];
        p0 += __builtin_popcountll(P[k] & c->L0[k]);
        p1 += __builtin_popcountll(P[k] & ~c->L0[k]);
    }
    if (imin(p0, c0) + imin(p1, c1) < need) return 0;
    int ord[H], col[H];
    int L = colourL(c, P, lw, ord, col);
    for (int i = L - 1; i >= 0 && col[i] >= need; i--) {
        int v = ord[i];
        clrb(P, v);
        u64 NP[HW];
        for (int k = 0; k < lw; k++) NP[k] = P[k] & c->ladj[v][k];
        int z = !(c->verts[v] & 1);
        c->solB[depth] = c->verts[v];
        if (searchB(c, NP, need - 1, c0 - z, c1 - !z, lw, depth + 1)) return 1;
    }
    return 0;
}

static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static int printed;
static void print_word(FILE *f, int w) { for (int i = 0; i < N; i++) fputc('0' + sym(w, N, i), f); }

static void leaf(Ctx *c, const u64 *Q, int s0, int s1) {
    c->cliques++;
    int q = 0, q0 = 0;
    for (int k = 0; k < HW; k++) { q += __builtin_popcountll(Q[k]); q0 += __builtin_popcountll(Q[k] & SUF0[k]); }
    int q1 = q - q0, b = c->b;
    c->sumQ += q;
    if (q < b) return;
    c->enough++;
    int c0 = c->a - s0, c1 = c->a - s1;
    if (imin(q0, c0) + imin(q1, c1) < b) return;
    c->capok++;
    int n = 0;
    for (int k = 0; k < HW; k++) { u64 x = Q[k]; while (x) { c->verts[n++] = H + k * 64 + __builtin_ctzll(x); x &= x - 1; } }
    int lw = (n + 63) / 64;
    memset(c->L0, 0, sizeof(u64) * lw);
    for (int i = 0; i < n; i++) { memset(c->ladj[i], 0, sizeof(u64) * lw); if (!(c->verts[i] & 1)) setb(c->L0, i); }
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++)
            if (getb(N1[c->verts[i]], c->verts[j] - H)) { setb(c->ladj[i], j); setb(c->ladj[j], i); }
    u64 P[HW]; memset(P, 0, sizeof P);
    for (int i = 0; i < n; i++) setb(P, i);
    if (searchB(c, P, b, c0, c1, lw, 0)) {
        c->completions++;
        pthread_mutex_lock(&mu);
        if (printed < 3) {
            printed++;
            printf("FOUND a code of size %d:", c->a + b);
            for (int i = 0; i < c->a; i++) { putchar(' '); print_word(stdout, c->solA[i]); }
            for (int i = 0; i < b; i++) { putchar(' '); print_word(stdout, c->solB[i]); }
            putchar('\n'); fflush(stdout);
        }
        pthread_mutex_unlock(&mu);
    }
}

static void enumA(Ctx *c, u64 *P, const u64 *Q, int depth, int s0, int s1) {
    c->nodesA++;
    int need = c->a - depth;
    if (need == 0) { leaf(c, Q, s0, s1); return; }
    int ord[H], col[H];
    int L = colourA(P, ord, col);
    for (int i = L - 1; i >= 0 && col[i] >= need; i--) {
        int v = ord[i];
        clrb(P, v);
        u64 NP[HW], NQ[HW];
        for (int k = 0; k < HW; k++) { NP[k] = P[k] & N0[v][k]; NQ[k] = Q[k] & N1[v][k]; }
        c->solA[depth] = v;
        int z = !(v & 1);
        enumA(c, NP, NQ, depth + 1, s0 + z, s1 + !z);
    }
}

/* ---------- parallel driver ---------- */
typedef struct { int v; u64 P[HW], Q[HW]; } Job;
static Job *jobs; static int njobs, nextjob, curA, curB;
static long long tot[7];
static int completed_jobs;

static void fail(const char *reason) {
    fprintf(stderr, "%s\n", reason);
    exit(2);
}

static Ctx *new_context(void) {
    Ctx *c = calloc(1, sizeof *c);
    if (!c) fail("context allocation failed");
    c->ladj = malloc(H * sizeof *c->ladj);
    if (!c->ladj) fail("adjacency allocation failed");
    return c;
}

static void *worker(void *arg) {
    (void)arg;
    int done = 0;
    Ctx *c = new_context();
    c->a = curA; c->b = curB;
    for (;;) {
        pthread_mutex_lock(&mu); int j = nextjob++; pthread_mutex_unlock(&mu);
        if (j >= njobs) break;
        u64 P[HW]; memcpy(P, jobs[j].P, sizeof P);
        c->solA[0] = jobs[j].v;
        int z = !(jobs[j].v & 1);
        enumA(c, P, jobs[j].Q, 1, z, !z);
        done++;
    }
    pthread_mutex_lock(&mu);
    completed_jobs += done;
    tot[0] += c->cliques; tot[1] += c->sumQ; tot[2] += c->enough; tot[3] += c->capok;
    tot[4] += c->completions; tot[5] += c->nodesA; tot[6] += c->nodesB;
    pthread_mutex_unlock(&mu);
    free(c->ladj); free(c);
    return NULL;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + 1e-9 * t.tv_nsec; }

static int run(int T, int nt, int amin, int amax) {
    int found_any = 0, exhausted = 0;
    jobs = malloc(sizeof(Job) * H);
    if (!jobs) fail("job allocation failed");
    for (int a = amin; a <= amax; a++) {
        completed_jobs = 0;
        int b = T - a;
        if (b > a || b < 0) { printf("skip a=%d (b=%d)\n", a, b); continue; }
        curA = a; curB = b; njobs = 0; nextjob = 0; memset(tot, 0, sizeof tot);
        double t0 = now();
        u64 P[HW]; for (int k = 0; k < HW; k++) P[k] = ~(u64)0;
        int ord[H], col[H];
        int L = colourA(P, ord, col);
        for (int i = L - 1; i >= 0 && col[i] >= a; i--) {
            int v = ord[i];
            clrb(P, v);
            Job *jb = &jobs[njobs++];
            jb->v = v;
            for (int k = 0; k < HW; k++) { jb->P[k] = P[k] & N0[v][k]; jb->Q[k] = N1[v][k]; }
        }
        pthread_attr_t at;
        if (pthread_attr_init(&at) || pthread_attr_setstacksize(&at, (size_t)64 << 20))
            fail("thread setup failed");
        pthread_t th[MAX_THREADS];
        for (int i = 0; i < nt; i++)
            if (pthread_create(&th[i], &at, worker, NULL)) fail("thread creation failed");
        if (pthread_attr_destroy(&at)) fail("thread attribute cleanup failed");
        for (int i = 0; i < nt; i++)
            if (pthread_join(th[i], NULL)) fail("thread join failed");
        if (completed_jobs != njobs) fail("incomplete search");
        printf("T=%d a=%d b=%d: first-0 cliques=%lld  sum|Q|=%lld  |Q|>=b:%lld  cap-feasible:%lld  completions=%lld  nodesA=%lld nodesB=%lld  jobs=%d  %.1fs\n",
               T, a, b, tot[0], tot[1], tot[2], tot[3], tot[4], tot[5], tot[6], njobs, now() - t0);
        fflush(stdout);
        if (tot[4]) found_any = 1;
        if (tot[0] == 0) { exhausted = 1; printf("no %d-clique among first-0 words, so no larger first-0 class exists\n", a); break; }
    }
    free(jobs);
    if (found_any) printf("RESULT: a code of size %d exists\n", T);
    else if (exhausted && amin == (T + 1) / 2) printf("RESULT: no code of size %d (all class sizes covered)\n", T);
    else printf("RESULT: no completion in the requested range of a (not a full proof)\n");
    return 0;
}

static int selftest(void) {
    int bad = 0;
    printf("N=%d words=%d conflicting pairs (distance<5)=%lld of %lld\n", N, W, conflicts, (long long)W * (W - 1) / 2);
    /* stripping a common first or last symbol does not change distance */
    for (int u = 0; u < W; u++)
        for (int v = u + 1; v < W; v++) {
            int d = lev(u, N, v, N);
            if (((u >> (N - 1)) & 1) == ((v >> (N - 1)) & 1)) {
                int m = (1 << (N - 1)) - 1;
                if (lev(u & m, N - 1, v & m, N - 1) != d) bad++;
            }
            if ((u & 1) == (v & 1) && lev(u >> 1, N - 1, v >> 1, N - 1) != d) bad++;
            if (lev(rev(u), N, rev(v), N) != d) bad++;
            if (lev(u ^ (W - 1), N, v ^ (W - 1), N) != d) bad++;
            if (lev(v, N, u, N) != d) bad++;
        }
    printf("stripping / reversal / complement / symmetry failures: %d\n", bad);
    /* tiny hand cases */
    int t1 = lev(0, 3, 7, 3), t2 = lev(0x5, 3, 0x2, 3), t3 = lev(0, 0, 7, 3);
    printf("hand cases: d(000,111)=%d (3)  d(101,010)=%d (2)  d(empty,111)=%d (3)\n", t1, t2, t3);
    if (t1 != 3 || t2 != 2 || t3 != 3) bad++;
    return bad ? 1 : 0;
}

/* Never accumulate more than N bits or store more than W words. */
static int read_words(int words[W]) {
    int n = 0, len = 0, w = 0;
    for (;;) {
        int ch = getchar();
        if (ch == '\r') {
            ch = getchar();
            if (ch != '\n') fail("expected LF after CR");
        }
        if (ch == EOF || ch == '\n') {
            if (ch == EOF && len == 0) break;
            if (len != N || n >= W) fail("invalid word length or too many words");
            words[n++] = w;
            len = w = 0;
            if (ch == EOF) break;
        } else {
            if ((ch != '0' && ch != '1') || len >= N) fail("invalid binary word");
            w = 2 * w + (ch - '0');
            len++;
        }
    }
    if (ferror(stdin) || !n) fail("empty input or read failure");
    return n;
}

static int check(const int *words, int n) {
    int mind = 99, bad = 0, hist[N + 1] = {0};
    for (int i = 0; i < n; i++)
        for (int j = i + 1; j < n; j++) {
            int d = lev(words[i], N, words[j], N);
            if (d < mind) mind = d;
            hist[d]++;
            if (d < D) bad++;
        }
    printf("%d words, minimum distance %d, pairs below %d: %d\nhistogram:", n, mind, D, bad);
    for (int d = 0; d <= N; d++) if (hist[d]) printf(" d=%d:%d", d, hist[d]);
    printf("\n");
    return bad ? 1 : 0;
}


/* Fix A = the first-0 words of a given code, then search for b = T - |A| first-1 words
 * under the same caps as the full search (a = |A| must be a largest class). */
static int complete(int T, const int *words, int n) {
    Ctx *c = new_context();
    u64 Q[HW]; for (int k = 0; k < HW; k++) Q[k] = ~(u64)0;
    int a = 0, s0 = 0, s1 = 0;
    for (int i = 0; i < n; i++) if (words[i] < H) {
        if (a >= H || a >= T) fail("too many first-0 words");
        for (int j = 0; j < a; j++) if (!getb(N0[words[i]], c->solA[j])) {
            free(c->ladj); free(c);
            printf("A is not a clique\n");
            return 1;
        }
        c->solA[a++] = words[i];
        for (int k = 0; k < HW; k++) Q[k] &= N1[words[i]][k];
        if (words[i] & 1) s1++; else s0++;
    }
    if (a < (T + 1) / 2) fail("first-0 class cannot be largest");
    c->a = a; c->b = T - a;
    leaf(c, Q, s0, s1);
    printf("fixed first-0 class of %d words, T=%d: completions=%lld (|Q| >= b: %lld)\n", a, T, c->completions, c->enough);
    free(c->ladj); free(c);
    return 0;
}

/* All upper limits are <= W. Check each digit before multiplication. */
static int number(const char *s, int low, int high) {
    if (!*s) fail("missing number");
    int v = 0;
    for (; *s; s++) {
        if (*s < '0' || *s > '9') fail("expected a decimal integer");
        int digit = *s - '0';
        if (v > high / 10 || (v == high / 10 && digit > high % 10))
            fail("number out of range");
        v = 10 * v + digit;
    }
    if (v < low) fail("number out of range");
    return v;
}

int main(int argc, char **argv) {
    if (argc == 2 && !strcmp(argv[1], "selftest")) {
        build();
        return selftest();
    }
    if (argc == 2 && !strcmp(argv[1], "check")) {
        int words[W];
        int n = read_words(words);
        return check(words, n);
    }
    if (argc == 3 && !strcmp(argv[1], "complete")) {
        int T = number(argv[2], 1, W);
        int words[W];
        int n = read_words(words);
        build();
        return complete(T, words, n);
    }
    if (argc >= 4 && argc <= 6 && !strcmp(argv[1], "run")) {
        int T = number(argv[2], 1, W), nt = number(argv[3], 1, MAX_THREADS);
        int first = (T + 1) / 2;
        int amin = argc > 4 ? number(argv[4], first, T) : first;
        int amax = argc > 5 ? number(argv[5], amin, T) : T;
        build();
        printf("N=%d conflicting pairs=%lld\n", N, conflicts);
        return run(T, nt, amin, amax);
    }
    fprintf(stderr, "usage: see header\n");
    return 2;
}
