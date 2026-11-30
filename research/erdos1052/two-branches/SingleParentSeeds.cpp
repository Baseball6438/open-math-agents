#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using U = uint64_t;
using Wide = __uint128_t;

int main() {
    constexpr U cap = 137438953476ULL;
    constexpr U step = 768, first = 257;
    constexpr int block = 1 << 17;
    std::vector<int> primes, offsets;
    for (int p = 5; p < 250; p += 2) {
        bool prime = p % 3 != 0;
        for (int g : primes) {
            if (g*g > p) break;
            if (p % g == 0) prime = false;
        }
        if (!prime) continue;
        primes.push_back(p);
        int offset = 0;
        while ((first + step*offset) % p != 0) ++offset;
        offsets.push_back(offset);
    }
    for (U start = 0; first + step*start <= cap; start += block) {
        std::vector<bool> keep(block, true);
        for (size_t n = 0; n < primes.size(); ++n) {
            int i = offsets[n];
            for (; i < block; i += primes[n]) keep[i] = false;
            offsets[n] = i - block;
        }
        for (int i = 0; i < block; ++i) {
            if (!keep[i]) continue;
            U p = first + step*(start+i);
            if (p > cap) break;
            U x = 2;
            for (int j = 0; j < 6; ++j) x = Wide(x)*x % p;
            for (int k = 6; k+2 <= __builtin_ctzll(p-1); ++k) {
                if (x == p-1) std::cout << k << " " << p << "\n";
                x = Wide(x)*x % p;
            }
        }
    }
}
