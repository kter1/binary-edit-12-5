// Independent suffix search. An edit-ball collision is a conflict.
// No assumed optimum for shorter words, and no constraints after 9 zeros.
#include <algorithm>
#include <array>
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
using U = uint64_t;
using Mask = array<U, 64>;
static int word[4096];
static Mask incompatible[4096];
static void mark(Mask &a, int i) { a[i >> 6] |= U(1) << (i & 63); }
static void removeBit(Mask &a, int i) { a[i >> 6] &= ~(U(1) << (i & 63)); }
static bool contains(const Mask &a, int i) {
  return (a[i >> 6] >> (i & 63)) & 1;
}

// A leading 1 sentinel preserves length and leading zero digits.
template <class F> void step(int x, F emit) {
  emit(x);
  int n = 31 - __builtin_clz(unsigned(x));
  for (int b = 0; b <= n; b++) {
    int bit = 1 << b, lo = x & (bit - 1), hi = x - lo;
    emit(hi * 2 + lo);
    emit(hi * 2 + lo + bit);
    if (b < n) {
      emit(x ^ bit);
      emit((x >> (b + 1)) * bit + lo);
    }
  }
}
static Mask ballOwners[32768], original[4096];
static void graph() {
  for (int x = 0; x < 4096; ++x)
    step(4096 + x,
         [&](int y) { step(y, [&](int z) { mark(ballOwners[z], x); }); });
  for (int x = 0; x < 4096; ++x)
    step(4096 + x, [&](int y) {
      step(y, [&](int z) {
        for (int j = 0; j < 64; ++j)
          original[x][j] |= ballOwners[z][j];
      });
    });
  // Order the even words by repeatedly removing the lowest residual
  // degree in the compatibility graph. Complement for the odd words.
  int degree[2048] = {};
  for (int i = 0; i < 2048; i++)
    for (int j = 0; j < 2048; j++)
      degree[i] += !contains(original[2 * i], 2 * j);
  for (int pos = 2047; pos >= 0; --pos) {
    int x = min_element(degree, degree + 2048) - degree;
    word[pos] = 2 * x;
    word[2048 + pos] = 4095 - 2 * x;
    degree[x] = 10000;
    for (int j = 0; j < 2048; j++)
      degree[j] -= !contains(original[2 * x], 2 * j);
  }
  long long conflicts = 0;
  for (int x = 0; x < 4096; ++x) {
    if (!contains(original[x], x))
      abort();
    for (int y = 0; y < 4096; ++y) {
      if (contains(original[x], y) != contains(original[y], x))
        abort();
      conflicts += x < y && contains(original[x], y);
      if (contains(original[word[x]], word[y]))
        mark(incompatible[x], y);
    }
  }
  fprintf(stderr, "conflicting unordered pairs %lld\n", conflicts);
}

// Remove independent sets of the compatibility graph. Each one uses
// at most one spot of a clique. A solution needs a vertex left over.
template <int blocks> static void uncover(Mask &rest, int colors, int start) {
  while (colors--) {
    int b = start;
    while (b < blocks && !rest[b])
      ++b;
    if (b == blocks)
      return;
    Mask same;
    copy(rest.begin() + b, rest.begin() + blocks, same.begin() + b);
    for (; b < blocks; ++b)
      while (same[b]) {
        int x = b * 64 + __builtin_ctzll(same[b]);
        removeBit(rest, x);
        removeBit(same, x);
        for (int j = b; j < blocks; j++)
          same[j] &= incompatible[x][j];
      }
  }
}
static atomic<bool> reported{false};
static int target = 17;
struct Stats {
  long long groups = 0, pool = 0, hits = 0;
  int selected[18];
  // Choose need more vertices freely, with either final bit.
  bool finish(Mask &avail, int need, int start) {
    Mask left;
    copy(avail.begin() + start, avail.end(), left.begin() + start);
    uncover<64>(left, need - 1, start);
    for (int j = 63; j >= start; --j)
      while (left[j]) {
        int v = 64 * j + 63 - __builtin_clzll(left[j]);
        removeBit(left, v);
        removeBit(avail, v);
        selected[target - need] = v;
        if (need == 1)
          return true;
        Mask child;
        for (int b = start; b < 64; ++b)
          child[b] = avail[b] & ~incompatible[v][b];
        if (finish(child, need - 1, start))
          return true;
      }
    return false;
  }
  void pick(const Mask &avail, int v, int depth) {
    selected[depth] = v;
    Mask child;
    for (int i = 0; i < 64; ++i)
      child[i] = avail[i] & ~incompatible[v][i];
    if (depth == 8) {
      ++groups;
      U extra = 0;
      for (int b = 0; b < 32; ++b)
        extra |= child[b];
      int n = 0;
      for (int b = 32; b < 64; ++b)
        n += __builtin_popcountll(child[b]);
      pool += n;
      if ((extra || n >= target - 9) &&
          finish(child, target - 9, extra ? 0 : 32)) {
        ++hits;
        if (!reported.exchange(true)) {
          for (int i = 0; i < target; ++i) {
            for (int bit = 11; bit >= 0; --bit)
              putchar('0' + ((word[selected[i]] >> bit) & 1));
            putchar('\n');
          }
          fflush(stdout);
        }
      }
      return;
    }
    // Before nine choices, branch only on the zero-ending words.
    Mask mustUse = child;
    uncover<32>(mustUse, 7 - depth, 0);
    for (int j = 31; j >= 0; --j)
      while (mustUse[j]) {
        int w = 64 * j + 63 - __builtin_clzll(mustUse[j]);
        removeBit(mustUse, w);
        removeBit(child, w);
        pick(child, w, depth + 1);
      }
  }
};
int main(int argc, char **argv) {
  int arg[4] = {};
  if (argc != 5) {
    fprintf(stderr, "usage: crosscheck TARGET THREADS STRIDE OFFSET\n");
    return 2;
  }
  for (int i = 0; i < 4; i++) {
    auto p = argv[i + 1], end = p + strlen(p);
    auto r = from_chars(p, end, arg[i]);
    if (r.ec != errc() || r.ptr != end)
      return 2;
  }
  target = arg[0];
  int threads = arg[1], stride = arg[2], offset = arg[3];
  if (target < 16 || target > 18 || threads < 1 || threads > 8 || stride < 1 ||
      stride > 2048 || offset < 0 || offset >= stride)
    return 2;
#ifdef EDIT_TEST_GRAPH
  // Test builds only. Indices below 2048 represent the majority class.
  fprintf(stderr, "SYNTHETIC GRAPH ONLY\n");
  for (int i = 0; i < 4096; ++i) {
    word[i] = i;
    incompatible[i].fill(~U(0));
  }
  int u, v;
  while (scanf("%d %d", &u, &v) == 2) {
    if (u < 0 || u >= v || v >= 4096)
      return 2;
    removeBit(incompatible[u], v);
    removeBit(incompatible[v], u);
  }
#else
  graph();
#endif
  auto begin = chrono::steady_clock::now();
  auto seconds = [&]() {
    return chrono::duration<double>(chrono::steady_clock::now() - begin)
        .count();
  };
  struct Task {
    Mask available;
    int first;
  };
  vector<Task> tasks;
  Mask all;
  all.fill(~U(0));
  Mask starters = all;
  uncover<32>(starters, 8, 0);
  for (int x = 2047; x >= 0; --x)
    if (contains(starters, x)) {
      removeBit(all, x);
      tasks.push_back({all, x});
    }
  fprintf(stderr, "roots %zu\n", tasks.size());
  vector<Stats> results(tasks.size());
  atomic<size_t> next{size_t(offset)};
  vector<thread> pool;
  for (int i = 0; i < threads; i++)
    pool.emplace_back([&]() {
      while (true) {
        size_t id = next.fetch_add(stride);
        if (id >= tasks.size())
          return;
        if (stride == 1 && id % 100 == 0)
          fprintf(stderr, "root %zu started %.2f\n", id, seconds());
        results[id].pick(tasks[id].available, tasks[id].first, 0);
      }
    });
  for (auto &t : pool)
    t.join();
  Stats total;
  for (auto &s : results) {
    total.groups += s.groups;
    total.pool += s.pool;
    total.hits += s.hits;
  }
  fprintf(stderr,
          "target %d stride %d off %d groups %lld pool %lld hits %lld seconds "
          "%.3f\n",
          target, stride, offset, total.groups, total.pool, total.hits,
          seconds());
  return 0;
}
