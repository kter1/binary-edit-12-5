#include <algorithm>
#include <atomic>
#include <charconv>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>

using namespace std;
constexpr int M = 2048;
struct Set {
  uint64_t a[M / 64] = {};
  void put(int x) { a[x / 64] |= 1ull << (x % 64); }
  void del(int x) { a[x / 64] &= ~(1ull << (x % 64)); }
  Set operator&(const Set &t) const {
    Set z;
    for (int j = 0; j < M / 64; j++)
      z.a[j] = a[j] & t.a[j];
    return z;
  }
  int pop() const {
    int n = 0;
    for (auto x : a)
      n += __builtin_popcountll(x);
    return n;
  }
};
Set edge[M], crossEdge[M], univ;
// Unit-cost edit distance, including all leading zero bits.
int dist(int x, int y) {
  int d[13];
  for (int i = 0; i <= 12; i++)
    d[i] = i;
  for (int i = 1; i <= 12; i++) {
    int p = d[0];
    d[0] = i;
    for (int j = 1; j <= 12; j++) {
      int u = min({p + (((x >> (12 - i)) ^ (y >> (12 - j))) & 1), d[j] + 1,
                   d[j - 1] + 1});
      p = d[j];
      d[j] = u;
    }
  }
  return d[12];
}
// Greedily color a candidate graph by removing independent sets.
// A k-clique uses at most one vertex per color. In reverse color order
// only vertices of color k or higher can be the first member chosen.
// Earlier colors stay in the candidate set for deeper recursive calls.
int branch(Set p, int k, int *order) {
  int n = 0;
  for (int i = 0; i < M / 64; i++)
    while (p.a[i]) {
      Set q = p;
      for (int j = i; j < M / 64; j++)
        while (q.a[j]) {
          int x = 64 * j + __builtin_ctzll(q.a[j]);
          p.del(x);
          q.del(x);
          for (int b = j; b < M / 64; b++)
            q.a[b] &= ~edge[x].a[b];
          if (k <= 1)
            order[n++] = x;
        }
      k--;
    }
  return n;
}
int K = 9, target = 17;
atomic<bool> printed{false};
bool full = false;
int label[M];
struct Count {
  long long sets = 0, pool = 0, eligible = 0, completed = 0;
};
struct Search {
  int chosen[32];
  Count counts[13];
  // One extension per first group is enough to test feasibility.
  bool partner(Set p, int k) {
    int order[M];
    int n = branch(p, k, order);
    while (n) {
      int x = order[--n];
      p.del(x);
      chosen[target - k] = x;
      if (k == 1 || partner(p & edge[x], k - 1))
        return true;
    }
    return false;
  }
  // opp contains precisely the 1-prefixed words compatible with the chosen
  // 0-prefixed words.
  void visit(Set p, int k, const Set &opp) {
    int order[M];
    int n = branch(p, k, order);
    while (n) {
      int x = order[--n];
      p.del(x);
      chosen[K - k] = x;
      Set q = opp & crossEdge[x];
      if (k > 1)
        visit(p & edge[x], k - 1, q);
      else {
        int depth = K - k + 1;
        auto &row = counts[depth];
        ++row.sets;
        if (depth == 12 && full) {
          fprintf(stderr, "found 12 in one prefix class, bound failed\n");
          abort();
        }
        int size = q.pop();
        row.pool += size;
        if (size >= target - depth) {
          row.eligible++;
          if (partner(q, target - depth)) {
            row.completed++;
            if (!printed.exchange(true)) {
              for (int i = 0; i < target; i++) {
                int w = label[chosen[i]] + (i >= depth ? M : 0);
                for (int b = 11; b >= 0; b--)
                  putchar('0' + ((w >> b) & 1));
                putchar('\n');
              }
              fflush(stdout);
            }
          }
        }
        // After reaching nine, continue in the SAME branch order. At k<=1
        // all remaining vertices are eligible to branch, exactly once.
        if (full) {
          Set r = p & edge[x];
          if (r.pop())
            visit(r, k - 1, q);
        }
      }
    }
  }
};
struct Job {
  int x, y;
};
int main(int argc, char **argv) {
  auto usage = []() {
    fprintf(stderr, "usage: search K TARGET THREADS STRIDE OFFSET [all]\n");
    return 2;
  };
  if (argc != 6 && argc != 7)
    return usage();
  if (argc == 7) {
    if (strcmp(argv[6], "all") != 0)
      return usage();
    full = true;
  }
  int args[5];
  for (int i = 0; i < 5; i++) {
    const char *a = argv[i + 1];
    const char *end = a + strlen(a);
    auto r = from_chars(a, end, args[i]);
    if (r.ec != errc{} || r.ptr != end)
      return usage();
  }

  K = args[0];
  target = args[1];
  int nt = args[2], stride = args[3], off = args[4];
  if (K < 3 || K > 12 || target <= K || target > 22 || nt < 1 || nt > 8 ||
      stride < 1 || off < 0 || off >= stride)
    return usage();
  if (full && (K != 9 || (target != 17 && target != 18)))
    return usage();
  // Prefix 0 and prefix 1 induce identical compatibility graphs since a
  // common first bit cancels. Cross-prefix edges use the full distance.
  for (int i = 0; i < M; ++i)
    label[i] = i;
#ifdef EDIT_TEST_GRAPH
  // Test builds only. Both classes induce the same graph. The input lists
  // both copies, so take the first copy for the shared adjacency matrix.
  fprintf(stderr, "SYNTHETIC GRAPH ONLY\n");
  for (int i = 0; i < M; ++i)
    univ.put(i);
  int u, v;
  while (scanf("%d %d", &u, &v) == 2) {
    if (u < 0 || u >= v || v >= 2 * M)
      return 2;
    if (v < M) {
      edge[u].put(v);
      edge[v].put(u);
    } else if (u < M) {
      crossEdge[u].put(v - M);
    }
  }
#else
  for (int i = 0; i < M; i++) {
    univ.put(i);
    for (int j = 0; j < M; j++) {
      if (dist(i, j) >= 5)
        edge[i].put(j);
      if (dist(i, M + j) >= 5)
        crossEdge[i].put(j);
    }
  }
#endif
  // High-degree vertices first in the greedy coloring.
  int deg[M];
  for (int i = 0; i < M; i++)
    deg[i] = edge[i].pop();
  stable_sort(label, label + M, [&](int a, int b) { return deg[a] > deg[b]; });
  static Set e[M], c[M];
  for (int i = 0; i < M; i++)
    for (int j = 0; j < M; j++) {
      int a = label[i], b = label[j];
      if ((edge[a].a[b / 64] >> (b % 64)) & 1)
        e[i].put(j);
      if ((crossEdge[a].a[b / 64] >> (b % 64)) & 1)
        c[i].put(j);
    }
  copy(e, e + M, edge);
  copy(c, c + M, crossEdge);
  auto t = chrono::steady_clock::now();
  // Each job fixes the first two choices in the same reverse-color order.
  int xs[M], ys[M];
  Set p = univ;
  int nx = branch(p, K, xs);
  vector<Job> jobs;
  vector<Set> rem(M);
  while (nx) {
    int x = xs[--nx];
    p.del(x);
    Set q = p & edge[x];
    rem[x] = q;
    int ny = branch(q, K - 1, ys);
    while (ny) {
      int y = ys[--ny];
      jobs.push_back({x, y});
    }
  }
  fprintf(stderr, "jobs %zu\n", jobs.size());
  vector<thread> workers;
  atomic<size_t> index{0};
  vector<Search> rows(nt);
  for (int i = 0; i < nt; i++)
    workers.emplace_back([&, i] {
      int prev = -1;
      Set q;
      int pos = 0, ord[M];
      while (true) {
        size_t j = index++ * stride + off;
        if (j >= jobs.size())
          break;
        if (full && stride == 1 && j % 10000 == 0)
          fprintf(stderr, "assigned %zu seconds %.2f\n", j,
                  chrono::duration<double>(chrono::steady_clock::now() - t)
                      .count());
        auto [x, y] = jobs[j];
        // Assigned job indices increase, so each worker can replay deletions
        // up to y, including vertices skipped by the stride or another worker.
        if (prev != x) {
          q = rem[x];
          pos = branch(q, K - 1, ord);
          prev = x;
        }
        while (pos && ord[pos - 1] != y)
          q.del(ord[--pos]);
        if (!pos)
          abort();
        q.del(ord[--pos]);
        rows[i].chosen[0] = x;
        rows[i].chosen[1] = y;
        rows[i].visit(q & edge[y], K - 2, crossEdge[x] & crossEdge[y]);
      }
    });
  for (auto &th : workers)
    th.join();
  for (int k = K; k <= (full ? 12 : K); ++k) {
    Count sum;
    for (auto &v : rows) {
      auto &a = v.counts[k];
      sum.sets += a.sets;
      sum.eligible += a.eligible;
      sum.pool += a.pool;
      sum.completed += a.completed;
    }
    fprintf(stderr,
            "k %d target %d stride %d off %d first sets %lld eligible %lld "
            "pool total %lld completed %lld\n",
            k, target, stride, off, sum.sets, sum.eligible, sum.pool,
            sum.completed);
  }
  fprintf(stderr, "finished seconds %.4f\n",
          chrono::duration<double>(chrono::steady_clock::now() - t).count());
  return 0;
}
