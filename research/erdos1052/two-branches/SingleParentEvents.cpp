#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Unit = __uint128_t;

Unit read_integer() {
    std::string text;
    std::cin >> text;
    assert(!text.empty());
    Unit value = 0;
    for (char c : text) {
        assert(c >= '0' && c <= '9');
        value = 10 * value + c - '0';
    }
    return value;
}

struct Node {
    int parent, base;
    Unit lower, upper, subtree = 0, later_siblings = 0;
    bool available = false;
    std::vector<int> children;
};

struct Search {
    std::vector<Node> nodes;
    std::vector<bool> used;
    Unit low_target, high_target;
    uint64_t visits = 0;

    bool possible(int index, Unit low, Unit high, Unit remaining) {
        ++visits;
        if (low > high_target || high + remaining < low_target) return false;
        if (high >= low_target || index == int(nodes.size())) return true;
        auto &node = nodes[index];
        if (node.parent >= 0 && !nodes[node.parent].available)
            return possible(index + 1, low, high, remaining);

        Unit old = node.parent < 0 ? node.subtree : std::max(node.later_siblings, node.subtree);
        assert(remaining >= old);
        Unit others = remaining - old;
        Unit skipped = node.parent < 0 ? 0 : node.later_siblings;
        if (possible(index + 1, low, high, others + skipped)) return true;
        if (used[node.base]) return false;
        used[node.base] = true;
        if (node.parent >= 0) nodes[node.parent].available = false;
        node.available = true;
        bool answer = possible(index + 1, low + node.lower, high + node.upper,
                               others + node.subtree - node.upper);
        node.available = false;
        if (node.parent >= 0) nodes[node.parent].available = true;
        used[node.base] = false;
        return answer;
    }
};

int main() {
    int level, size;
    std::cin >> level >> size;
    assert(level == 80 && size > 0);
    Search s;
    s.nodes.resize(size);
    s.used.resize(size);
    for (int i = 0; i < size; ++i) {
        auto &node = s.nodes[i];
        std::cin >> node.parent;
        node.lower = read_integer();
        node.upper = read_integer();
        std::cin >> node.base;
        assert(node.parent < i && node.base >= 0 && node.base < size);
        if (node.parent >= 0) s.nodes[node.parent].children.push_back(i);
    }
    Unit remaining = (4 * level + 16) * (Unit(1) << (112 - level)) + 2048;
    for (int i = size - 1; i >= 0; --i) {
        auto &node = s.nodes[i];
        Unit best = 0;
        for (auto it = node.children.rbegin(); it != node.children.rend(); ++it) {
            auto &child = s.nodes[*it];
            child.later_siblings = best;
            best = std::max(best, child.subtree);
        }
        node.subtree = node.upper + best;
        if (node.parent < 0) remaining += node.subtree;
    }
    s.low_target = read_integer();
    s.high_target = read_integer();
    bool open = s.possible(0, 0, 0, remaining);
    std::cout << open << " " << s.visits << "\n";
}
