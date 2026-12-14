// Directly enumerate a specified family of real inputs without coloring.
// Compile the two original completion routines into this test executable.
#define main prefix_main
#include "../search.cpp"
#undef main
#define main suffix_main
#define target suffixTarget
#include "../crosscheck.cpp"
#undef target
#undef main

#include <bitset>
#include <fstream>
#include <iostream>
#include <string>

namespace {
using Words = vector<int>;
using Bits = bitset<4096>;
Bits adj[4096];
int rankP[M], rankR[4096];
long long total = 0, poolSum = 0, positive7 = 0, positive8 = 0;
long long allSum = 0, either7 = 0, either8 = 0;
bool saw_example = false;
Words example;

void require(bool ok, const char *what) {
    if (!ok) {
        cerr << "FAIL " << what << " after " << total << " groups\n";
        exit(1);
    }
}

int reverse12(int v) {
    int r = 0;
    for (int i = 0; i < 12; ++i) r = 2*r + ((v >> i) & 1);
    return r;
}

// List all larger-index neighbors in the current candidate list.
Words tail_neighbors(const Words &p, size_t i) {
    Words out;
    for (size_t j = i+1; j < p.size(); ++j)
        if (adj[p[i]][p[j]]) out.push_back(p[j]);
    return out;
}

// No graph coloring, class quotas, job splitting or shared branching code.
bool direct(const Words &p, size_t k) {
    if (k == 1) return !p.empty();
    for (size_t i = 0; i+k <= p.size(); ++i)
        if (direct(tail_neighbors(p,i), k-1)) return true;
    return false;
}

void compare_pools(const Words &a, const Bits &common) {
    Words opp, all;
    Set first;
    Mask reversed{};
    for (int v = 0; v < 4096; ++v) if (common[v]) {
        all.push_back(v);
        mark(reversed, rankR[v]);
        if (v >= M) {
            opp.push_back(v);
            first.put(rankP[v-M]);
        }
    }
    ++total;
    poolSum += opp.size();
    allSum += all.size();
    for (int k : {7, 8}) {
        bool p = direct(opp,k);
        bool s = all.size()==opp.size() ? p : direct(all,k);
        target = suffixTarget = 9+k;
        Search prefix{};
        Stats suffix{};
        auto candidates = reversed;
        require(prefix.partner(first,k)==p,"prefix partner");
        require(suffix.finish(candidates,k,all.size()==opp.size()?32:0)==s,
                "suffix finish");
        (k==7 ? positive7 : positive8) += p;
        (k==7 ? either7 : either8) += s;
        if (a==example) {
            require(p==(k==7) && s==(k==7),"Table 1 completion");
            require(all.size()==53,"Table 1 common neighbors");
            saw_example = true;
        }
    }
}

void enumerate(Words &a, const Words &p, Bits common) {
    if (a.size()==9) {
        compare_pools(a,common);
        return;
    }
    for (size_t i=0; i+(9-a.size())<=p.size(); ++i) {
        a.push_back(p[i]);
        enumerate(a, tail_neighbors(p,i), common & adj[p[i]]);
        a.pop_back();
    }
}
} // namespace

int main() {
    string w;
    ifstream input("code16.txt");
    for (int i=0; i<9; ++i) {
        require(bool(input>>w) && w.size()==12 && w[0]=='0' &&
                w.find_first_not_of("01")==string::npos,"word list");
        example.push_back(stoi(w,nullptr,2));
    }
    require(is_sorted(example.begin(),example.end()),"word order");
    graph(); // original suffix graph, including its native index order
    for (int i=0; i<4096; ++i) rankR[reverse12(word[i])] = i;
    for (int x=0; x<4096; ++x) {
        for (int y=0; y<x; ++y) {
            bool ok = dist(x,y)>=5;
            adj[x][y] = adj[y][x] = ok;
            require(ok!=contains(incompatible[rankR[x]],rankR[y]),"reversal");
        }
    }
    // Construct the prefix solver's local ranks on the original labels.
    int degree[M] = {};
    for (int i=0; i<M; ++i) {
        label[i] = i;
        for (int j=0; j<M; ++j) degree[i] += adj[i][j];
    }
    stable_sort(label,label+M,[&](int x,int y){return degree[x]>degree[y];});
    for (int i=0; i<M; ++i) rankP[label[i]] = i;
    for (int x=0; x<M; ++x)
        for (int y=0; y<M; ++y)
            if (adj[x+M][y+M]) edge[rankP[x]].put(rankP[y]);
    Words a{example[0],example[1]}, p;
    require(adj[a[0]][a[1]],"incompatible anchors");
    Bits common = adj[a[0]] & adj[a[1]];
    for (int i=0; i<M; ++i) if (common[i]) p.push_back(i);
    enumerate(a,p,common);
    cout << "groups " << total << " opposite pool " << poolSum << " all pool "
         << allSum << "\n";
    cout << "opposite only: seven " << positive7 << " eight " << positive8
         << "\neither class: seven " << either7 << " eight " << either8 << "\n";
    require(saw_example && positive7>0 && positive8==0 && either8==0,"outcome");
    cout << "PASS both routines agree with uncolored enumeration on this family\n";
}
