// Compare Section 8 to the production prefix selector and suffix color removal.
// Synthetic inputs only. No result of this test contributes to the upper bound.
#define main prefix_entry
#include "../search.cpp"
#undef main
#define main suffix_entry
#define target suffixTarget
#include "../crosscheck.cpp"
#undef target
#undef main
#include <random>

// Reference implementation of TakeColor using lists of vertices in rank order.
static vector<int> take_color(vector<int> &remaining) {
    vector<int> selected, rejected;
    for (int v : remaining) {
        bool available = true;
        for (int w : selected)
            if ((edge[w].a[v / 64] >> (v % 64)) & 1) {
                available = false;
                break;
            }
        (available ? selected : rejected).push_back(v);
    }
    remaining.swap(rejected);
    return selected;
}

int main() {
    mt19937 generator(114);
    int cases = 0, different = 0;
    for (int width : {32, 64}) for (int test = 0; test < 48; test++) {
        // Exercise masks on both halves of the suffix search.
        int shift = width == 32 ? 0 : M;
        int size = test % 12 == 0 ? 0 : 1 + (test * 73) % 144;
        vector<int> ranks;
        for (int v = 0; v < M; v++) ranks.push_back(v);
        shuffle(ranks.begin(), ranks.end(), generator);
        ranks.resize(size);
        sort(ranks.begin(), ranks.end());
        Set pool{};
        Mask mask{};
        for (int v : ranks) {
            pool.put(v);
            mark(mask, v + shift);
            edge[v] = {};
            incompatible[v + shift].fill(~U(0));
        }
        for (int x : ranks) for (int y : ranks)
            if (y > x && int(generator() % 100) < (test % 6) * 20) {
                edge[x].put(y);
                edge[y].put(x);
                removeBit(incompatible[x + shift], y + shift);
                removeBit(incompatible[y + shift], x + shift);
            }
        for (int r = 1; r <= 12; r++) {
            auto left = ranks;
            for (int j = 1; j < r && !left.empty(); j++) take_color(left);
            vector<int> suffix(left.rbegin(), left.rend()), prefix;
            while (!left.empty()) {
                auto group = take_color(left);
                prefix.insert(prefix.end(), group.begin(), group.end());
            }
            reverse(prefix.begin(), prefix.end());
            if (prefix != suffix) different++;

            int order[M];
            int count = branch(pool, r, order);
            vector<int> got_prefix, got_suffix;
            while (count) got_prefix.push_back(order[--count]);
            auto a = mask;
            if (width == 32) uncover<32>(a, r - 1, 0);
            else uncover<64>(a, r - 1, test % 2 == 0 ? 0 : 32);
            for (int j = width - 1; j >= 0; j--) while (a[j]) {
                int x = j * 64 + 63 - __builtin_clzll(a[j]);
                removeBit(a, x);
                got_suffix.push_back(x - shift);
            }
            if (got_prefix != prefix || got_suffix != suffix) {
                fprintf(stderr, "FAIL width %d test %d r %d\n", width, test, r);
                return 1;
            }
            cases++;
        }
    }
    if (!different) {
        fprintf(stderr, "FAIL the cases did not distinguish the branch orders\n");
        return 1;
    }
    printf("PASS %d prefix and %d suffix branch lists, %d distinct between solvers\n",
           cases, cases, different);
}
