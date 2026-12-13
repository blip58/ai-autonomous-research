// Independent finite certificate for the local cover number conjecture.
// C++17. No external data or libraries. Every check is active under -DNDEBUG.
// Bit i (least significant bit first) represents vertex i in [0,21).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {
using Row = std::uint32_t;
constexpr int n = 21, cutoff = 7;
using Graph = std::array<Row,n>;
constexpr Graph g = {
    1713500,765776,763297,443169,1749443,451084,781971,1374804,132127,
    1543402,512839,352962,2065552,1509623,789736,530174,1719878,1652607,
    1605288,512087,471697
};
constexpr Row bit(int i) { return Row(1) << i; }
constexpr bool has(Row a,int i) { return (a & bit(i)) != 0; }
void check(bool p) {
    if (!p) { std::cerr << "Certificate rejected\n"; std::exit(EXIT_FAILURE); }
}
Row measurementRow(char c,int i) {
    // A_mu = diag(mu_z) + diag(mu_x) * G over F2.
    return c == 'Z' ? bit(i) : c == 'X' ? g[i] : (g[i] ^ bit(i));
}
struct Basis {
    Graph rows{};   // where nonzero, row i has lowest set bit i
    int rank = 0;
    int push(Row a) {
        while (a) {
            int i = __builtin_ctz(a);
            if (!rows[i]) {
                rows[i] = a;
                ++rank;
                return i;
            }
            a ^= rows[i];
        }
        return -1;
    }
    void undo(int i) {
        if (i != -1) { rows[i] = 0; --rank; }
    }
};
struct Entry { std::string word; std::vector<Row> kernel; };
std::vector<Entry> entries;
std::string word(n,'Z');
std::uint64_t accounted = 0, visits = 0;
constexpr std::uint64_t pow3(int k) { return k ? 3 * pow3(k-1) : 1; }

void walk(int depth,Basis &b) {
    ++visits;
    if (b.rank > n-cutoff) {
        // Adding rows cannot lower rank. Count and skip all suffixes.
        accounted += pow3(n-depth);
        return;
    }
    if (depth == n) {
        ++accounted;
        check(b.rank == n-cutoff);  // excludes every nullity above seven
        Entry a{word,{}};
        for (int j=0; j<n; ++j) if (!b.rows[j]) {
            Row v = bit(j);
            for (int k=j-1; k>=0; --k)
                if (__builtin_parity(b.rows[k] & v)) v |= bit(k);
            // A direct check, independent of the chosen row reduction.
            for (int k=0; k<n; ++k)
                check(!__builtin_parity(measurementRow(word[k],k) & v));
            a.kernel.push_back(v);
        }
        check(a.kernel.size() == cutoff);
        entries.push_back(a);
        return;
    }
    for (char c : {'Z','X','Y'}) {
        word[depth] = c;
        int added = b.push(measurementRow(c,depth));
        walk(depth+1,b);
        b.undo(added);
    }
}
bool twoAxes(const Entry &a,const Entry &b,const Entry &c) {
    for (int j=0; j<n; ++j) {
        char x=a.word[j], y=b.word[j], z=c.word[j];
        if (x != y && y != z && z != x) return false;
    }
    return true;
}
int spanRank(const Entry &a,const Entry &b,const Entry &c) {
    Basis joint;
    for (auto *s : {&a,&b,&c})
        for (Row v : s->kernel) joint.push(v);
    return joint.rank;
}
void verifyColoring() {
    Graph h = g;
    for (int i : {19,8,5,7,17,18,1,15})
        for (int j=0; j<n; ++j)
            if (has(h[i],j)) h[j] ^= h[i] ^ bit(j);
    constexpr int col[n] = {0,1,0,2,2,0,2,2,2,1,1,0,3,3,3,0,1,1,2,3,3};
    for (int i=0; i<n; ++i) {
        check(0 <= col[i] && col[i] < 4);
        for (int j=0; j<n; ++j)
            if (has(h[i],j)) check(col[i] != col[j]);
    }
    std::cout << "LC four-coloring: OK\n";
}
} // namespace

int main() {
    Row seen = 1;
    int edges = 0;
    for (int i=0; i<n; ++i) {
        check(g[i] < bit(n) && !has(g[i],i));
        for (int j=0; j<n; ++j) {
            check(has(g[i],j) == has(g[j],i));
            if (j < i && has(g[i],j)) ++edges;
        }
    }
    for (int k=0; k<n; ++k)
        for (int i=0; i<n; ++i) if (has(seen,i)) seen |= g[i];
    check(seen == bit(n)-1);
    std::cout << "simple connected graph: " << n << " vertices, " << edges << " edges\n";
    Basis empty;
    walk(0,empty);
    check(accounted == pow3(n) && entries.size() == 40);
    std::sort(entries.begin(),entries.end(),[](const Entry &a,const Entry &b) {
        return a.word < b.word;
    });
    std::cout << "settings accounted: " << accounted << ", visited prefixes: " << visits
              << "\nmaximum nullity: " << cutoff << ", attaining settings: " << entries.size() << "\n";
    for (int i=0; i<int(entries.size()); ++i) {
        std::cout << i << ' ' << entries[i].word;
        for (Row v : entries[i].kernel) std::cout << ' ' << v;
        std::cout << '\n';
    }
    int triples=0, restricted=0, spanning=0, best=-1, bad=0;
    for (int i=0; i<int(entries.size()); ++i)
        for (int j=0; j<i; ++j)
            for (int k=0; k<j; ++k) {
                ++triples;
                const auto &a=entries[i], &b=entries[j], &c=entries[k];
                int r=spanRank(a,b,c);
                if (r==n) {
                    if (!spanning) std::cout << "first spanning triple (0-based sorted IDs): "
                                             << k << ' ' << j << ' ' << i << '\n';
                    ++spanning;
                }
                if (twoAxes(a,b,c)) {
                    ++restricted;
                    best=std::max(best,r);
                    if (r==n) ++bad;
                }
            }
    check(triples==9880 && spanning>0 && bad==0);
    std::cout << "triples: " << triples << ", spanning: " << spanning << "\n"
              << "two-axis triples: " << restricted << ", best rank: " << best
              << ", spanning: " << bad << '\n';
    verifyColoring();
}
