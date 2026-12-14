// Compare the actual pair predicates used by both executables.
#define main prefix_entry
#include "search.cpp"
#undef main
#define main suffix_entry
#define target suffixTarget
#include "crosscheck.cpp"
#undef target
#undef main

static int choose(int n, int k) {
  int value = 1;
  for (int i = 1; i <= k; ++i)
    value = value * (n - i + 1) / i;
  return value;
}

// Synthetic graphs, never emitted as binary codes. One complete graph of
// order 17, then the same graph with one cross edge removed.
static bool exercise(int n, bool broken) {
  K = 9;
  target = suffixTarget = 17;
  printed = true;
  reported = true;
  full = true;
  Set first, second;
  Mask rest{};
  for (int i = 0; i < n; ++i) {
    first.put(i);
    if (i)
      mark(rest, i);
    edge[i] = {};
    crossEdge[i] = {};
    for (int j = 0; j < n; ++j)
      if (i != j)
        edge[i].put(j);
    for (int j = 0; j < 17 - n; ++j)
      if (!(broken && i == 0 && j == 0))
        crossEdge[i].put(j);
  }
  for (int j = 0; j < 17 - n; ++j) {
    second.put(j);
    mark(rest, M + j);
  }
  for (int i = 0; i < 17; ++i) {
    int x = i < n ? i : M + i - n;
    incompatible[x].fill(0);
    mark(incompatible[x], x);
  }
  if (broken) {
    mark(incompatible[0], M);
    mark(incompatible[M], 0);
  }
  Search prefix;
  prefix.visit(first, 9, second);
  for (int k = 9; k <= 11; ++k) {
    auto row = prefix.counts[k];
    if (row.sets != choose(n, k) || row.completed != (!broken && k == n))
      return false;
  }
  Stats suffix;
  suffix.pick(rest, 0, 0);
  return suffix.groups == choose(n - 1, 8) && suffix.hits == !broken;
}

int main() {
  graph();
  bool seen[4096] = {};
  long long pairs = 0, bad = 0;
  for (int i = 0; i < 4096; i++) {
    int x = word[i];
    if (x < 0 || x >= 4096 || seen[x] || (x & 1) != i / 2048)
      return 1;
    seen[x] = true;
    for (int j = 0; j < i; j++) {
      int y = word[j];
      bool close = dist(x, y) < 5;
      int a = min(x, y), b = max(x, y);
      if (a >= 2048) {
        a -= 2048;
        b -= 2048;
      }
      if (close != contains(incompatible[i], j) || close != (dist(a, b) < 5)) {
        fprintf(stderr, "disagreement for words %d and %d\n", x, y);
        return 1;
      }
      bad += close;
      pairs++;
    }
  }
  printf("PASS %lld pairs, %lld conflicts, %lld compatible\n", pairs, bad,
         pairs - bad);
  for (int n = 9; n <= 11; ++n)
    for (bool broken : {false, true})
      if (!exercise(n, broken)) {
        fprintf(stderr, "synthetic test failed at n=%d broken=%d\n", n, broken);
        return 1;
      }
  puts("PASS both searches on 3 positive and 3 negative synthetic cases");
}
