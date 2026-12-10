// Given positive integer lower edge costs and an inclusive cutoff from stdin,
// enumerate all first-goal walks within that cost on a reversible pebble line.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>

using Cost = std::int64_t;
using Mask = std::uint32_t;
struct Label {
    std::uint64_t count = 0;
    std::vector<int> witness;
};

int main() {
    int n;
    Cost cutoff;
    if (!(std::cin >> n >> cutoff) || n < 2 || n > 21 || cutoff <= 0 || cutoff > (Cost{1} << 50))
        throw std::invalid_argument("outside certified input range");
    std::vector<Cost> weight(n);
    for (auto& c : weight)
        if (!(std::cin >> c) || c <= 0 || c > (Cost{1} << 50))
            throw std::invalid_argument("invalid integer edge lower bound");
    const Mask size = Mask{1} << n, goal = size / 2;
    auto neighbors = [&](Mask s, auto fn) {
        Mask available = ((s << 1) | 1) & (size - 1);
        int occupied = std::popcount(s);
        while (available) {
            Mask bit = available & (0 - available);
            available ^= bit;
            int k = occupied - ((s & bit) != 0);
            fn(s ^ bit, k, std::countr_zero(bit) + 1);
        }
    };
    using Entry = std::pair<Cost, Mask>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> heap;
    // Clipping at cutoff+1 preserves the Bellman inequalities.
    std::vector<Cost> h(size, cutoff + 1);
    h[goal] = 0;
    heap.emplace(0, goal);
    while (!heap.empty()) {
        auto [value, s] = heap.top();
        heap.pop();
        if (h[s] != value) continue;
        neighbors(s, [&](Mask u, int k, int) {
            Cost next = value + weight[k];
            if (next < h[u]) {
                h[u] = next;
                heap.emplace(next, u);
            }
        });
    }
    if (h[goal] != 0) throw std::logic_error("goal potential");
    std::uint64_t arcs = 0;
    for (Mask s = 0; s < size; ++s)
        neighbors(s, [&](Mask u, int k, int) {
            ++arcs;
            if (h[s] > h[u] + weight[k]) throw std::logic_error("Bellman inequality");
        });
    std::vector<int> hist(n,0), path;
    std::map<std::vector<int>,Label> labels;
    std::uint64_t prefixes = 0;
    auto dfs = [&](auto&& self, Mask s, Cost cost) -> void {
        if (cost + h[s] > cutoff) return;
        ++prefixes;
        if (s == goal) {
            auto& label = labels[hist];
            ++label.count;
            if (label.count == 1) label.witness = path;
            return;
        }
        neighbors(s, [&](Mask u, int k, int j) {
            ++hist[k];
            path.push_back(j);
            self(self, u, cost + weight[k]);
            path.pop_back();
            --hist[k];
        });
    };
    dfs(dfs, 0, 0);
    std::cout << size << ' ' << arcs << ' ' << prefixes << '\n';
    for (const auto& [histogram,item] : labels) {
        std::cout << item.count;
        for (int count : histogram) std::cout << ' ' << count;
        for (int toggle : item.witness) std::cout << ' ' << toggle;
        std::cout << '\n';
    }
}
