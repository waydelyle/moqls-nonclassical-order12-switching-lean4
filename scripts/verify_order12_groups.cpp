// Self-contained C++17 enumerator for all five groups of order 12:
// C12, Dic3, D12, A4, and C2 x C6 (equivalently V4 x C3).
// Verifies normalized orthomorphism counts, clique counts up to 5-MOLS(12),
// single equivalence orbit of all 1,440 5-MOLS(12) over C2 x C6, and
// 0 disconnected 2-symbol incidence graphs across all 665,280 pair tests.

#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <set>
#include <string>
#include <vector>

using Map = std::array<int, 12>;

static int op_tbl[12][12];
static int left_div[12][12]; // left_div[x][y] = x^{-1} * y
static Map cur_map;
static std::vector<Map> orthos;
static std::vector<std::vector<int>> adj;
static long long clique_cnt[7];
static long long disconnected_pairs = 0;
static long long pair_tests = 0;
static std::vector<int> cur_clique;
static std::set<std::array<Map, 4>> normalized_4cliques;

static void gen_orthos(int k, int used_img, int used_diff) {
    if (k == 12) {
        orthos.push_back(cur_map);
        return;
    }
    for (int j = 1; j < 12; ++j) {
        int d = left_div[k][j];
        if (!((used_img >> j) & 1) && !((used_diff >> d) & 1)) {
            cur_map[k] = j;
            gen_orthos(k + 1, used_img | (1 << j), used_diff | (1 << d));
        }
    }
}

static void scan_4clique() {
    std::array<Map, 4> item;
    for (int i = 0; i < 4; ++i) {
        item[i] = orthos[cur_clique[i]];
    }
    normalized_4cliques.insert(item);

    int words[144][7];
    int where[7][7][12][12];
    for (int i = 0; i < 12; ++i) {
        for (int j = 0; j < 12; ++j) {
            int idx = i * 12 + j;
            words[idx][0] = i;
            words[idx][1] = j;
            words[idx][2] = op_tbl[j][i];
            for (int a = 0; a < 4; ++a) {
                words[idx][3 + a] = op_tbl[j][item[a][i]];
            }
            for (int a = 0; a < 7; ++a) {
                for (int b = 0; b < 7; ++b) {
                    if (a != b) {
                        where[a][b][words[idx][a]][words[idx][b]] = idx;
                    }
                }
            }
        }
    }

    for (int a = 0; a < 7; ++a) {
        for (int x = 0; x < 12; ++x) {
            for (int y = 0; y < x; ++y) {
                ++pair_tests;
                bool vis[144] = {};
                int q[144];
                int head = 0, tail = 0;
                int start = where[a][(a + 1) % 7][x][0];
                vis[start] = true;
                q[tail++] = start;
                while (head < tail) {
                    int u = q[head++];
                    for (int b = 0; b < 7; ++b) {
                        if (b == a) continue;
                        int v = where[a][b][x + y - words[u][a]][words[u][b]];
                        if (!vis[v]) {
                            vis[v] = true;
                            q[tail++] = v;
                        }
                    }
                }
                if (tail != 24) {
                    ++disconnected_pairs;
                }
            }
        }
    }
}

static void search_cliques(const std::vector<int>& candidates) {
    for (int u : candidates) {
        cur_clique.push_back(u);
        ++clique_cnt[cur_clique.size()];
        if (cur_clique.size() == 4) {
            scan_4clique();
        }
        std::vector<int> next_cands;
        for (int v : adj[u]) {
            if (std::binary_search(candidates.begin(), candidates.end(), v)) {
                next_cands.push_back(v);
            }
        }
        search_cliques(next_cands);
        cur_clique.pop_back();
    }
}

static bool verify_single_orbit_v4xc3() {
    std::set<std::array<Map, 4>> reached;
    std::array<Map, 6> maps{};
    for (int i = 0; i < 12; ++i) {
        maps[1][i] = i;
    }
    std::copy(normalized_4cliques.begin()->begin(), normalized_4cliques.begin()->end(), maps.begin() + 2);

    std::array<int, 3> p{1, 2, 3};
    do {
        for (int sign : {1, 2}) {
            for (int z = 0; z < 12; ++z) {
                for (int h = 0; h < 6; ++h) {
                    for (int k = 0; k < 6; ++k) {
                        if (h == k) continue;
                        auto aut = [&](int x) {
                            return (x % 4 ? p[x % 4 - 1] : 0) + 4 * ((sign * (x / 4)) % 3);
                        };
                        std::array<Map, 4> reduced;
                        for (int i = 0; i < 12; ++i) {
                            auto norm = [&](int l) {
                                int dz = left_div[maps[h][z]][maps[l][z]];
                                int di = left_div[maps[h][i]][maps[l][i]];
                                return aut(left_div[dz][di]);
                            };
                            int col = 0;
                            for (int l = 0; l < 6; ++l) {
                                if (l != h && l != k) {
                                    reduced[col++][norm(k)] = norm(l);
                                }
                            }
                        }
                        std::sort(reduced.begin(), reduced.end());
                        reached.insert(reduced);
                    }
                }
            }
        }
    } while (std::next_permutation(p.begin(), p.end()));

    return reached == normalized_4cliques && reached.size() == 1440;
}

int main() {
    std::vector<std::array<int, 4>> alt4;
    std::array<int, 4> perm{0, 1, 2, 3};
    do {
        int inv = 0;
        for (int i = 0; i < 4; ++i) {
            for (int j = 0; j < i; ++j) {
                if (perm[i] < perm[j]) ++inv;
            }
        }
        if (inv % 2 == 0) alt4.push_back(perm);
    } while (std::next_permutation(perm.begin(), perm.end()));

    struct Expected {
        const char* name;
        long long c1, c2, c3, c4, c5;
    };
    const Expected table[5] = {
        {"C12", 0, 0, 0, 0, 0},
        {"Dic3", 0, 0, 0, 0, 0},
        {"D12", 6336, 3456, 0, 0, 0},
        {"A4", 3840, 0, 0, 0, 0},
        {"C2xC6", 16512, 32256, 7680, 1440, 0},
    };

    for (const auto& exp : table) {
        std::string name(exp.name);
        auto t0 = std::chrono::steady_clock::now();
        for (int x = 0; x < 12; ++x) {
            for (int y = 0; y < 12; ++y) {
                if (name == "C12") {
                    op_tbl[x][y] = (x + y) % 12;
                } else if (name == "C2xC6") {
                    op_tbl[x][y] = ((x ^ y) % 4) + 4 * ((x / 4 + y / 4) % 3);
                } else if (name == "A4") {
                    for (int k = 0; k < 4; ++k) perm[k] = alt4[x][alt4[y][k]];
                    op_tbl[x][y] = static_cast<int>(
                        std::find(alt4.begin(), alt4.end(), perm) - alt4.begin()
                    );
                } else {
                    int shift = (name == "Dic3" && x >= 6 && y >= 6) ? 3 : 0;
                    int rot = (x < 6) ? (y % 6) : (6 - (y % 6));
                    op_tbl[x][y] = 6 * ((x / 6) ^ (y / 6)) + ((x % 6) + rot + shift) % 6;
                }
                left_div[x][op_tbl[x][y]] = y;
            }
        }

        orthos.clear();
        cur_map.fill(0);
        gen_orthos(1, 1, 1);

        int n = static_cast<int>(orthos.size());
        adj.assign(n, {});
        std::fill(clique_cnt, clique_cnt + 7, 0);
        std::vector<int> all_verts(n);
        for (int i = 0; i < n; ++i) {
            all_verts[i] = i;
            for (int j = i + 1; j < n; ++j) {
                int mask = 1;
                int k = 1;
                for (; k < 12; ++k) {
                    int bit = 1 << left_div[orthos[i][k]][orthos[j][k]];
                    if (mask & bit) break;
                    mask |= bit;
                }
                if (k == 12) adj[i].push_back(j);
            }
        }

        search_cliques(all_verts);
        auto dt_ms = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - t0
        ).count();

        std::cout << "GROUP " << name
                  << " orthos=" << clique_cnt[1]
                  << " edges=" << clique_cnt[2]
                  << " triangles=" << clique_cnt[3]
                  << " 4-cliques=" << clique_cnt[4]
                  << " 5-cliques=" << clique_cnt[5]
                  << " time_ms=" << dt_ms << "\n";

        if (clique_cnt[1] != exp.c1 || clique_cnt[2] != exp.c2 || clique_cnt[3] != exp.c3 ||
            clique_cnt[4] != exp.c4 || clique_cnt[5] != exp.c5) {
            std::cerr << "FAIL: count mismatch for group " << name << "\n";
            return 1;
        }
    }

    if (pair_tests != 665280 || disconnected_pairs != 0) {
        std::cerr << "FAIL: expected 665280 pair tests with 0 disconnected, got "
                  << pair_tests << " / " << disconnected_pairs << "\n";
        return 1;
    }

    if (!verify_single_orbit_v4xc3()) {
        std::cerr << "FAIL: orbit verification for C2xC6 5-MOLS(12) failed\n";
        return 1;
    }

    std::cout << "PASS [Order-12 groups]: all 5 groups enumerated; 1440 5-MOLS(12) over C2xC6 "
              << "form 1 equivalence orbit with 0 disconnected 2-symbol graphs across 665280 tests "
              << "(0 5-cliques / 6-MOLS(12)).\n";
    return 0;
}
