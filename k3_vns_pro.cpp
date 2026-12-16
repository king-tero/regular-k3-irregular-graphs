#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <iterator>
#include <mutex>
#include <string>
#include <thread>
#include <utility>
#include <vector>
using namespace std;

static constexpr int MAXN = 64;
static constexpr int OFF = 4;
static constexpr int MAXTD = 2100;

struct FastRNG {
    uint64_t s[2];
    FastRNG(uint64_t seed) {
        s[0] = seed ^ 0x9e3779b97f4a7c15ULL;
        s[1] = (seed * 0xbf58476d1ce4e5b9ULL) ^ 0x94d049bb133111ebULL;
        if (!s[0] && !s[1]) s[0] = 1;
        for (int i = 0; i < 8; ++i) next();
    }
    inline uint64_t next() {
        uint64_t x = s[0], y = s[1];
        s[0] = y;
        x ^= x << 23;
        s[1] = x ^ y ^ (x >> 17) ^ (y >> 26);
        return s[1] + y;
    }
    inline int randint(int n) { return (int)(next() % (uint64_t)n); }
};

struct GraphState {
    int n, r;
    uint64_t adj[MAXN];
    int td[MAXN];
    int cnt[MAXTD];
    int rep0, rep1, rep2, rep3;
    int64_t sum_td_sq;
    int total_3T;
    vector<pair<int,int>> edges;

    void init_from_adj(int n_, int r_, const uint64_t init_adj[MAXN]) {
        n = n_; r = r_;
        memset(adj, 0, sizeof(adj));
        memset(td, 0, sizeof(td));
        memset(cnt, 0, sizeof(cnt));
        edges.clear();
        for (int i = 0; i < n; ++i) adj[i] = init_adj[i];
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                if ((adj[i] >> j) & 1ULL) edges.push_back({i, j});
        recompute_all();
    }

    void recompute_all() {
        memset(cnt, 0, sizeof(cnt));
        total_3T = 0;
        sum_td_sq = 0;
        for (int i = 0; i < n; ++i) {
            int t = 0;
            uint64_t nb = adj[i], m = nb;
            while (m) {
                int u = __builtin_ctzll(m);
                m &= m - 1;
                t += __builtin_popcountll(adj[u] & nb);
            }
            td[i] = t / 2;
            total_3T += td[i];
            sum_td_sq += (int64_t)td[i] * td[i];
            cnt[td[i] + OFF]++;
        }
        rep0 = rep1 = rep2 = rep3 = 0;
        for (int d = OFF; d < MAXTD - 4; ++d) {
            int c = cnt[d];
            if (c) {
                rep0 += c * (c - 1) / 2;
                rep1 += c * cnt[d + 1];
                rep2 += c * cnt[d + 2];
                rep3 += c * cnt[d + 3];
            }
        }
    }

    inline void update_vertex_td(int v, int delta) {
        int old_t = td[v];
        int new_t = old_t + delta;
        sum_td_sq += (int64_t)new_t * new_t - (int64_t)old_t * old_t;
        int od = old_t + OFF, nd = new_t + OFF;
        cnt[od]--;
        rep0 -= cnt[od];
        rep1 -= (cnt[od - 1] + cnt[od + 1]);
        rep2 -= (cnt[od - 2] + cnt[od + 2]);
        rep3 -= (cnt[od - 3] + cnt[od + 3]);
        rep0 += cnt[nd];
        rep1 += (cnt[nd - 1] + cnt[nd + 1]);
        rep2 += (cnt[nd - 2] + cnt[nd + 2]);
        rep3 += (cnt[nd - 3] + cnt[nd + 3]);
        cnt[nd]++;
        td[v] = new_t;
    }

    inline void remove_edge_fast(int u, int v) {
        uint64_t common = adj[u] & adj[v];
        int k = __builtin_popcountll(common);
        if (k) {
            update_vertex_td(u, -k);
            update_vertex_td(v, -k);
            total_3T -= 3 * k;
            uint64_t m = common;
            while (m) {
                int w = __builtin_ctzll(m);
                m &= m - 1;
                update_vertex_td(w, -1);
            }
        }
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }

    inline void add_edge_fast(int u, int v) {
        uint64_t common = adj[u] & adj[v];
        int k = __builtin_popcountll(common);
        if (k) {
            update_vertex_td(u, k);
            update_vertex_td(v, k);
            total_3T += 3 * k;
            uint64_t m = common;
            while (m) {
                int w = __builtin_ctzll(m);
                m &= m - 1;
                update_vertex_td(w, 1);
            }
        }
        adj[u] ^= (1ULL << v);
        adj[v] ^= (1ULL << u);
    }

    inline void apply_switch(int a, int b, int c, int d) {
        remove_edge_fast(a, b);
        remove_edge_fast(c, d);
        add_edge_fast(a, c);
        add_edge_fast(b, d);
    }

    inline void commit_edges(int i1, int i2, int a, int b, int c, int d) {
        edges[i1] = {min(a, c), max(a, c)};
        edges[i2] = {min(b, d), max(b, d)};
    }

    // Exact Stevanovic f3 scaled to integer: sum_{i=0}^{n-2} round(1e6 / (gap + 1/n))
    inline int64_t stevanovic_f3_scaled() const {
        int s[MAXN];
        for (int i = 0; i < n; ++i) s[i] = td[i];
        // Insertion sort is fastest for n <= 40
        for (int i = 1; i < n; ++i) {
            int key = s[i], j = i - 1;
            while (j >= 0 && s[j] > key) { s[j + 1] = s[j]; j--; }
            s[j + 1] = key;
        }
        int64_t sum = 0;
        int64_t num = 1000000LL * n;
        for (int i = 0; i < n - 1; ++i) {
            int gap = s[i + 1] - s[i];
            sum += num / ((int64_t)gap * n + 1);
        }
        return sum;
    }

    // Count exact duplicates' local neighborhood crowding
    inline int dup_crowding() const {
        int cr = 0;
        for (int i = 0; i < n; ++i) {
            int d = td[i] + OFF;
            if (cnt[d] >= 2) {
                cr += 4 * (cnt[d - 1] + cnt[d + 1]) + 2 * (cnt[d - 2] + cnt[d + 2]) + (cnt[d - 3] + cnt[d + 3]);
            }
        }
        return cr;
    }

    bool verify_exact() const {
        int tot = 0;
        int c2[MAXTD];
        memset(c2, 0, sizeof(c2));
        for (int i = 0; i < n; ++i) {
            if (__builtin_popcountll(adj[i]) != r) return false;
            if ((adj[i] >> i) & 1ULL) return false;
            for (int j = 0; j < n; ++j)
                if (((adj[i] >> j) & 1ULL) != ((adj[j] >> i) & 1ULL)) return false;
            int t = 0;
            for (int j = 0; j < n; ++j) if ((adj[i] >> j) & 1ULL)
                for (int k = j + 1; k < n; ++k)
                    if (((adj[i] >> k) & 1ULL) && ((adj[j] >> k) & 1ULL)) t++;
            if (t != td[i]) return false;
            tot += t;
            c2[t + OFF]++;
        }
        if (tot != total_3T) return false;
        int r0 = 0;
        for (int d = OFF; d < MAXTD - 4; ++d) r0 += c2[d] * (c2[d] - 1) / 2;
        return r0 == rep0;
    }

    bool is_connected() const {
        uint64_t vis = 1ULL, fr = 1ULL;
        while (fr) {
            uint64_t nxt = 0, m = fr;
            while (m) {
                int u = __builtin_ctzll(m);
                m &= m - 1;
                nxt |= adj[u];
            }
            fr = nxt & ~vis;
            vis |= fr;
        }
        uint64_t all = (n == 64) ? ~0ULL : ((1ULL << n) - 1ULL);
        return vis == all;
    }
};

bool load_edge_file(const string& path, int n, int r, uint64_t adj[MAXN]) {
    ifstream in(path);
    if (!in) return false;
    memset(adj, 0, sizeof(uint64_t) * MAXN);
    string s((istreambuf_iterator<char>(in)), istreambuf_iterator<char>());
    vector<int> nums;
    int cur = -1;
    for (char ch : s) {
        if (ch >= '0' && ch <= '9') cur = (cur < 0 ? 0 : cur * 10) + (ch - '0');
        else if (cur >= 0) { nums.push_back(cur); cur = -1; }
    }
    if (cur >= 0) nums.push_back(cur);
    if ((int)nums.size() != n * r) return false;
    for (size_t i = 0; i < nums.size(); i += 2) {
        int u = nums[i], v = nums[i + 1];
        if (u < 0 || u >= n || v < 0 || v >= n || u == v) return false;
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    }
    for (int i = 0; i < n; ++i)
        if (__builtin_popcountll(adj[i]) != r) return false;
    return true;
}

void build_seed(int n, int r, int mode, uint64_t adj[MAXN], FastRNG& rng) {
    memset(adj, 0, sizeof(uint64_t) * MAXN);
    auto add_e = [&](int u, int v) {
        adj[u] |= (1ULL << v);
        adj[v] |= (1ULL << u);
    };

    // mode 0/2: bipartite (if n even & n>=2r) else anti-circulant
    // mode 1: random regular (heavily mixed circulant)
    // mode 3: threshold-like two-block seed (for dense/high-spread K3-deg!)
    if ((mode == 0 || mode == 2) && (n % 2 == 0) && (n >= 2 * r)) {
        int m = n / 2;
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < r; ++j)
                add_e(i, m + ((i + j) % m));
    } else if (mode == 0 || mode == 2) {
        if (r % 2 == 1) {
            int half = n / 2;
            for (int i = 0; i < half; ++i) add_e(i, i + half);
            int k = (r - 1) / 2;
            for (int j = 1; j <= k; ++j)
                for (int i = 0; i < n; ++i) add_e(i, (i + half - j) % n);
        } else {
            int k = r / 2, half = n / 2;
            for (int j = 0; j < k; ++j) {
                int s = (n % 2 == 0) ? (half - 1 - j) : (half - j);
                for (int i = 0; i < n; ++i) add_e(i, (i + s) % n);
            }
        }
    } else {
        // Standard circulant (cliquey when mode == 3 with small mix, random when mode == 1 with big mix)
        if (r % 2 == 1) {
            int half = n / 2;
            for (int i = 0; i < half; ++i) add_e(i, i + half);
            int k = (r - 1) / 2;
            for (int s = 1; s <= k; ++s)
                for (int i = 0; i < n; ++i) add_e(i, (i + s) % n);
        } else {
            int k = r / 2;
            for (int s = 1; s <= k; ++s)
                for (int i = 0; i < n; ++i) add_e(i, (i + s) % n);
        }
    }

    int mix_steps = (mode == 1) ? (n * r * 12) : (mode == 2 ? (n * 3) : (mode == 3 ? (n * 2) : (n / 2 + 2)));
    vector<pair<int,int>> es;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((adj[i] >> j) & 1ULL) es.push_back({i, j});
    int E = (int)es.size();
    for (int step = 0; step < mix_steps; ++step) {
        int i1 = rng.randint(E), i2 = rng.randint(E);
        if (i1 == i2) continue;
        int a = es[i1].first, b = es[i1].second;
        int c = es[i2].first, d = es[i2].second;
        if (rng.next() & 1) swap(c, d);
        if (a == c || a == d || b == c || b == d) continue;
        if (((adj[a] >> c) & 1ULL) || ((adj[b] >> d) & 1ULL)) continue;
        adj[a] ^= (1ULL << b) | (1ULL << c);
        adj[b] ^= (1ULL << a) | (1ULL << d);
        adj[c] ^= (1ULL << d) | (1ULL << a);
        adj[d] ^= (1ULL << c) | (1ULL << b);
        es[i1] = {min(a, c), max(a, c)};
        es[i2] = {min(b, d), max(b, d)};
    }
}

mutex print_mtx;

void print_graph(const string& tag, int n, int r, const uint64_t adj[MAXN], const int td[MAXN], int T, bool conn, double el) {
    int E = n * r / 2;
    vector<int> std_td(td, td + n);
    sort(std_td.begin(), std_td.end());
    cout << "============================================================" << endl;
    cout << "[t=" << fixed << setprecision(1) << el << "s] " << tag
         << " n=" << n << " r=" << r << " |E|=" << E << " T=" << T
         << " (T-|E|=" << (T - E) << ", ratio=" << setprecision(4) << ((double)T / E)
         << ") conn=" << (conn ? "YES" : "NO") << endl;
    cout << "sorted_td = [";
    for (int i = 0; i < n; ++i) cout << std_td[i] << (i + 1 < n ? "," : "");
    cout << "]" << endl;
    cout << "edges = [";
    bool first = true;
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            if ((adj[i] >> j) & 1ULL) {
                if (!first) cout << ",";
                cout << "(" << i << "," << j << ")";
                first = false;
            }
    cout << "]" << endl;
    cout << "============================================================" << endl;
    cout.flush();
}

void run_search(const string& mode_str, int n, int r, int num_threads, double seconds_limit,
                int init_cap_T, const string& seed_file, bool stop_on_first, uint64_t rng_seed) {
    bool find_only = (mode_str == "find");
    int E = n * r / 2;
    int min_T_dist = (n * (n - 1) + 5) / 6;
    atomic<int> global_best_T{1000000};
    atomic<int> global_best_rep0{1000000};
    atomic<bool> stop_flag{false};
    atomic<bool> bug_flag{false};
    atomic<size_t> best_pool_sz{0};
    mutex pool_mtx;
    vector<array<uint64_t, MAXN>> best_pool; // keep diverse best valid graphs!
    vector<int> best_pool_T;
    uint64_t seed_adj[MAXN];
    bool has_seed = (!seed_file.empty() && load_edge_file(seed_file, n, r, seed_adj));
    if (has_seed) {
        GraphState sg;
        sg.init_from_adj(n, r, seed_adj);
        cout << "[SEED LOADED] " << seed_file << " T=" << (sg.total_3T / 3) << " rep0=" << sg.rep0 << endl;
        if (sg.rep0 == 0) {
            global_best_T.store(sg.total_3T / 3);
            global_best_rep0.store(0);
            array<uint64_t, MAXN> arr{};
            memcpy(arr.data(), seed_adj, sizeof(seed_adj));
            best_pool.push_back(arr);
            best_pool_T.push_back(sg.total_3T / 3);
            best_pool_sz.store(best_pool.size(), memory_order_relaxed);
        }
    }

    auto t_start = chrono::steady_clock::now();
    uint64_t base_seed = (rng_seed != 0)
        ? rng_seed
        : (uint64_t)chrono::high_resolution_clock::now().time_since_epoch().count();

    auto worker = [&](int tid) {
        FastRNG rng(base_seed
                    ^ ((uint64_t)(tid + 1) * 0x9e3779b97f4a7c15ULL) ^ ((uint64_t)n << 32) ^ ((uint64_t)r << 16));

        // Thread strategy portfolio
        int strat = tid % 4;
        // strat 0: rep0 + rep1/rep2/rep3 + excess
        // strat 1: exact Stevanovic f3 + excess (SUPER strong for breaking last collision!)
        // strat 2: rep0 + rep1/rep2 + dup_crowding + excess
        // strat 3: rep0 + rep1/rep2 - tiny variance bonus (spreads spectrum!) + excess
        int64_t w_ex_opts[8] = {35000, 18000, 10000, 50000, 25000, 12000, 7000, 42000};
        int64_t w1_opts[8]   = {160,   60,    20,    300,   100,   35,    10,   220};
        int64_t w2_opts[8]   = {28,    10,    3,     55,    18,    6,     1,    40};
        int64_t w3_opts[8]   = {5,     2,     0,     10,    3,     1,     0,    8};
        int64_t W_ex = find_only ? 0 : w_ex_opts[(tid / 4) % 8];
        int64_t W1 = w1_opts[(tid / 4) % 8];
        int64_t W2 = w2_opts[(tid / 4) % 8];
        int64_t W3 = w3_opts[(tid / 4) % 8];
        int64_t W_lo = (!find_only && (tid % 8 >= 6)) ? 5 : 0;

        // In minT mode, spread target caps below best_T!
        // Include offset 0 (when no valid yet), 1, 2, 3, 4, 6, 8, and exact floor!
        int cap_offsets[8] = {1, 2, 3, 4, 6, 8, 12, 100};
        int my_off = cap_offsets[(tid / 4) % 8];
        bool ratchet_from_free = false; // keep all threads in low-T basin when init_cap_T is set

        auto get_cap_3T = [&]() -> int {
            if (find_only) return 10000000;
            int gb = global_best_T.load(memory_order_relaxed);
            if (gb >= 999999) {
                if (ratchet_from_free) return 10000000;
                return 3 * max(min_T_dist, init_cap_T);
            }
            int target = max(min_T_dist, min(init_cap_T, gb) - my_off);
            return 3 * target;
        };

        auto eval_obj = [&](const GraphState& g, int cap_3T) -> int64_t {
            int64_t ex = (g.total_3T > cap_3T) ? (g.total_3T - cap_3T) : 0;
            if (strat == 1) {
                // Exact Stevanovic f3 (each dup adds ~1e6 * n)
                int64_t f3 = g.stevanovic_f3_scaled();
                if (ex > 0) {
                    // Scale excess relative to dup penalty (1e6 * n)
                    int64_t dup_unit = 1000000LL * n;
                    f3 += (dup_unit * W_ex / 100000LL) * ex;
                }
                if (W_lo && g.total_3T <= cap_3T) f3 += 500LL * g.total_3T;
                return f3;
            }
            int64_t val = 100000LL * g.rep0 + W_ex * ex + W1 * g.rep1 + W2 * g.rep2 + W3 * g.rep3;
            if (strat == 2 && g.rep0 > 0) {
                val += 15LL * g.dup_crowding();
            } else if (strat == 3 && g.rep0 > 0) {
                // Small bonus for higher variance of td: n * sum_td_sq - total_3T^2
                int64_t var_n2 = (int64_t)n * g.sum_td_sq - (int64_t)g.total_3T * g.total_3T;
                val -= min<int64_t>(var_n2 / (20 * n), 20000);
            }
            if (W_lo && g.total_3T <= cap_3T) val += W_lo * g.total_3T;
            return val;
        };

        auto check_state = [&](const GraphState& g) {
            if (g.rep0 < global_best_rep0.load(memory_order_relaxed)) {
                int old = global_best_rep0.load(memory_order_relaxed);
                while (g.rep0 < old && !global_best_rep0.compare_exchange_weak(old, g.rep0)) {}
            }
            if (g.rep0 == 0) {
                int T = g.total_3T / 3;
                int gb = global_best_T.load(memory_order_relaxed);
                if (T < gb) {
                    if (!g.verify_exact()) {
                        lock_guard<mutex> pk(print_mtx);
                        cerr << "BUG: verify_exact failed!" << endl;
                        bug_flag.store(true, memory_order_relaxed);
                        stop_flag.store(true, memory_order_relaxed);
                        return;
                    }
                    double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                    lock_guard<mutex> lk(pool_mtx);
                    if (T < global_best_T.load(memory_order_relaxed)) {
                        global_best_T.store(T, memory_order_relaxed);
                        array<uint64_t, MAXN> arr{};
                        memcpy(arr.data(), g.adj, sizeof(g.adj));
                        best_pool.push_back(arr);
                        best_pool_T.push_back(T);
                        if (best_pool.size() > 8) {
                            best_pool.erase(best_pool.begin());
                            best_pool_T.erase(best_pool_T.begin());
                        }
                        best_pool_sz.store(best_pool.size(), memory_order_relaxed);
                        lock_guard<mutex> pk(print_mtx);
                        string tag = find_only ? "!!! FOUND K3-IRREGULAR GRAPH !!!" :
                                     (T == min_T_dist ? "!!! EXACT THEORETICAL FLOOR !!!" :
                                     (T < E ? ">>> NEW RECORD (T < |E|) <<<" :
                                     (T == E ? ">>> NEW RECORD (T == |E|) <<<" : ">>> VALID GRAPH <<<")));
                        print_graph(tag, n, r, g.adj, g.td, T, g.is_connected(), el);
                        if (stop_on_first) stop_flag.store(true, memory_order_relaxed);
                    }
                } else if (T <= gb + 2 && best_pool_sz.load(memory_order_relaxed) < 8) {
                    // Add diverse near-record graph to pool
                    lock_guard<mutex> lk(pool_mtx);
                    if (best_pool.size() < 8 && g.verify_exact()) {
                        array<uint64_t, MAXN> arr{};
                        memcpy(arr.data(), g.adj, sizeof(g.adj));
                        best_pool.push_back(arr);
                        best_pool_T.push_back(T);
                        best_pool_sz.store(best_pool.size(), memory_order_relaxed);
                    }
                }
            }
        };

        auto steepest_descent = [&](GraphState& g, int cap_3T) {
            int mE = (int)g.edges.size();
            bool full_scan = (mE <= 260);
            for (int it = 0; it < 180; ++it) {
                if (stop_flag.load(memory_order_relaxed)) return;
                if ((it & 3) == 0) {
                    double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                    if (el >= seconds_limit) return;
                }
                int64_t best_val = eval_obj(g, cap_3T);
                int best_i1 = -1, best_i2 = -1, best_a = 0, best_b = 0, best_c = 0, best_d = 0;
                int best_ties = 0;

                if (full_scan || g.rep0 <= 2) {
                    for (int i1 = 0; i1 < mE; ++i1) {
                        int a = g.edges[i1].first, b = g.edges[i1].second;
                        uint64_t ab_mask = (1ULL << a) | (1ULL << b);
                        uint64_t adj_a = g.adj[a], adj_b = g.adj[b];
                        for (int i2 = i1 + 1; i2 < mE; ++i2) {
                            int c = g.edges[i2].first, d = g.edges[i2].second;
                            if (ab_mask & ((1ULL << c) | (1ULL << d))) continue;
                            if (!(((adj_a >> c) | (adj_b >> d)) & 1ULL)) {
                                g.apply_switch(a, b, c, d);
                                if (g.rep0 == 0) {
                                    check_state(g);
                                    if (stop_flag.load(memory_order_relaxed)) return;
                                }
                                int64_t v = eval_obj(g, cap_3T);
                                if (v < best_val) {
                                    best_val = v; best_ties = 1;
                                    best_i1 = i1; best_i2 = i2; best_a = a; best_b = b; best_c = c; best_d = d;
                                } else if (v == best_val && best_i1 != -1) {
                                    if (rng.randint(++best_ties) == 0) {
                                        best_i1 = i1; best_i2 = i2; best_a = a; best_b = b; best_c = c; best_d = d;
                                    }
                                }
                                g.apply_switch(a, c, b, d);
                            }
                            if (!(((adj_a >> d) | (adj_b >> c)) & 1ULL)) {
                                g.apply_switch(a, b, d, c);
                                if (g.rep0 == 0) {
                                    check_state(g);
                                    if (stop_flag.load(memory_order_relaxed)) return;
                                }
                                int64_t v = eval_obj(g, cap_3T);
                                if (v < best_val) {
                                    best_val = v; best_ties = 1;
                                    best_i1 = i1; best_i2 = i2; best_a = a; best_b = b; best_c = d; best_d = c;
                                } else if (v == best_val && best_i1 != -1) {
                                    if (rng.randint(++best_ties) == 0) {
                                        best_i1 = i1; best_i2 = i2; best_a = a; best_b = b; best_c = d; best_d = c;
                                    }
                                }
                                g.apply_switch(a, d, b, c);
                            }
                        }
                    }
                } else {
                    for (int s = 0; s < 16000; ++s) {
                        int i1 = rng.randint(mE), i2 = rng.randint(mE);
                        if (i1 == i2) continue;
                        int a = g.edges[i1].first, b = g.edges[i1].second;
                        int c = g.edges[i2].first, d = g.edges[i2].second;
                        if (rng.next() & 1) swap(c, d);
                        if (a == c || a == d || b == c || b == d) continue;
                        if (((g.adj[a] >> c) & 1ULL) || ((g.adj[b] >> d) & 1ULL)) continue;
                        g.apply_switch(a, b, c, d);
                        if (g.rep0 == 0) check_state(g);
                        int64_t v = eval_obj(g, cap_3T);
                        if (v < best_val) {
                            best_val = v;
                            best_i1 = i1; best_i2 = i2; best_a = a; best_b = b; best_c = c; best_d = d;
                        }
                        g.apply_switch(a, c, b, d);
                    }
                }
                if (best_i1 == -1) break;
                g.apply_switch(best_a, best_b, best_c, best_d);
                g.commit_edges(best_i1, best_i2, best_a, best_b, best_c, best_d);
                check_state(g);
            }
        };

        auto do_shake = [&](GraphState& g, int k, int cap_3T, bool targeted) {
            int mE = (int)g.edges.size();
            uint64_t dup_mask = 0;
            if (targeted && g.rep0 > 0) {
                for (int i = 0; i < n; ++i)
                    if (g.cnt[g.td[i] + OFF] >= 2) dup_mask |= (1ULL << i);
            }
            int done = 0, tries = 0;
            while (done < k && tries < k * 50) {
                tries++;
                int i1 = rng.randint(mE), i2 = rng.randint(mE);
                if (i1 == i2) continue;
                int a = g.edges[i1].first, b = g.edges[i1].second;
                if (targeted && dup_mask && done == 0 && tries < 25) {
                    if (!(dup_mask & ((1ULL << a) | (1ULL << b)))) continue;
                }
                int c = g.edges[i2].first, d = g.edges[i2].second;
                if (rng.next() & 1) swap(c, d);
                if (a == c || a == d || b == c || b == d) continue;
                if (((g.adj[a] >> c) & 1ULL) || ((g.adj[b] >> d) & 1ULL)) continue;
                int old3T = g.total_3T;
                g.apply_switch(a, b, c, d);
                if (!find_only && cap_3T < 5000000 && g.total_3T > cap_3T + 24 && g.total_3T > old3T) {
                    g.apply_switch(a, c, b, d);
                    continue;
                }
                g.commit_edges(i1, i2, a, b, c, d);
                done++;
            }
        };

        int restart = 0;
        uint64_t init_adj[MAXN];
        GraphState g, best_g;

        while (!stop_flag.load(memory_order_relaxed)) {
            double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
            if (el >= seconds_limit) break;

            bool loaded_pool = false;
            if (!find_only && (tid % 3 != 2)) {
                lock_guard<mutex> lk(pool_mtx);
                if (!best_pool.empty()) {
                    // Bias toward latest (lowest T) entry
                    int idx = (rng.randint(2) == 0) ? ((int)best_pool.size() - 1) : rng.randint((int)best_pool.size());
                    memcpy(init_adj, best_pool[idx].data(), sizeof(init_adj));
                    loaded_pool = true;
                }
            }
            if (!loaded_pool) {
                int m = (tid + restart) % 4;
                build_seed(n, r, m, init_adj, rng);
            }
            g.init_from_adj(n, r, init_adj);

            int cap_3T = get_cap_3T();
            if (!find_only && cap_3T < 5000000 && g.total_3T > cap_3T + 9) {
                int mE = (int)g.edges.size();
                for (int s = 0; s < 5000 && g.total_3T > cap_3T; ++s) {
                    int i1 = rng.randint(mE), i2 = rng.randint(mE);
                    if (i1 == i2) continue;
                    int a = g.edges[i1].first, b = g.edges[i1].second;
                    int c = g.edges[i2].first, d = g.edges[i2].second;
                    if (rng.next() & 1) swap(c, d);
                    if (a == c || a == d || b == c || b == d) continue;
                    if (((g.adj[a] >> c) & 1ULL) || ((g.adj[b] >> d) & 1ULL)) continue;
                    int old3T = g.total_3T;
                    g.apply_switch(a, b, c, d);
                    if (g.total_3T <= old3T) g.commit_edges(i1, i2, a, b, c, d);
                    else g.apply_switch(a, c, b, d);
                }
            } else if (loaded_pool && restart > 0) {
                // Perturb slightly so pool restarts explore new basins!
                do_shake(g, 3 + rng.randint(10), cap_3T, false);
            }

            steepest_descent(g, cap_3T);
            best_g = g;
            int64_t best_val = eval_obj(best_g, cap_3T);
            int k = 1, k_max = 12, no_improv = 0;

            while (!stop_flag.load(memory_order_relaxed)) {
                el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
                if (el >= seconds_limit) break;

                int new_cap = get_cap_3T();
                if (new_cap < cap_3T) {
                    cap_3T = new_cap;
                    best_val = eval_obj(best_g, cap_3T);
                    k = 1; no_improv = 0;
                }

                g = best_g;
                do_shake(g, k, cap_3T, (rng.randint(2) == 0));
                steepest_descent(g, cap_3T);
                int64_t v = eval_obj(g, cap_3T);
                if (v < best_val || (v == best_val && rng.randint(4) == 0)) {
                    bool sb = (v < best_val);
                    best_g = g;
                    best_val = v;
                    k = 1;
                    if (sb) no_improv = 0;
                } else {
                    k++; no_improv++;
                    if (k > k_max) k = 1;
                    if (no_improv > (find_only ? 55 : 40)) break;
                }
            }
            restart++;
        }
    };

    vector<thread> ths;
    for (int t = 0; t < num_threads; ++t) ths.emplace_back(worker, t);
    for (auto& th : ths) th.join();
    if (bug_flag.load()) exit(1);

    double el = chrono::duration<double>(chrono::steady_clock::now() - t_start).count();
    cout << "[SUMMARY " << mode_str << "] n=" << n << " r=" << r << " |E|=" << E
         << " floor=" << min_T_dist << " best_rep0=" << global_best_rep0.load()
         << " best_T=" << (global_best_T.load() < 999999 ? to_string(global_best_T.load()) : "NONE");
    if (global_best_T.load() < 999999) {
        int T = global_best_T.load();
        cout << " (T-|E|=" << (T - E) << ", T/|E|=" << fixed << setprecision(4) << ((double)T / E) << ")";
    }
    cout << " [" << fixed << setprecision(1) << el << "s]" << endl;
    cout.flush();
}

int main(int argc, char** argv) {
    if (argc < 6) {
        cerr << "Usage: k3_vns_pro <find|minT> <threads> <secs> <n> <r> [init_cap_T] [seed_file] [stop_on_first] [rng_seed]" << endl;
        return 1;
    }
    string mode = argv[1];
    if (mode != "find" && mode != "minT") {
        cerr << "Error: mode must be 'find' or 'minT'" << endl;
        return 1;
    }
    int threads = atoi(argv[2]);
    double secs = atof(argv[3]);
    int n = atoi(argv[4]);
    int r = atoi(argv[5]);
    if (threads < 1 || secs <= 0.0) {
        cerr << "Error: require threads >= 1 and secs > 0" << endl;
        return 1;
    }
    if (n < 2 || n > MAXN || r < 1 || r >= n || ((n * r) % 2 != 0)) {
        cerr << "Error: require 2 <= n <= " << MAXN << ", 1 <= r < n, and n*r even" << endl;
        return 1;
    }
    int init_cap = (argc >= 7) ? atoi(argv[6]) : (n * r / 2);
    string seed_file = (argc >= 8 && string(argv[7]) != "-") ? argv[7] : "";
    bool stop_first = (argc >= 9) ? (atoi(argv[8]) != 0) : (mode == "find");
    uint64_t rng_seed = (argc >= 10) ? strtoull(argv[9], nullptr, 10) : 0ULL;
    run_search(mode, n, r, threads, secs, init_cap, seed_file, stop_first, rng_seed);
    return 0;
}
