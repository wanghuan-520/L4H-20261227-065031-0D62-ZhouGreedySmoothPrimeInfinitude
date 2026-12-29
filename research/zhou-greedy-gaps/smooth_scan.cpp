#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;

Integer power_mod(Integer a, Integer e, Integer n) {
    Integer value = 1;
    while (e != 0) {
        if (e % 2 != 0) value = __uint128_t(value) * a % n;
        a = __uint128_t(a) * a % n;
        e /= 2;
    }
    return value;
}

bool prime(Integer n) {
    if (n < 2) return false;
    for (Integer p : std::array<Integer,12>{2,3,5,7,11,13,17,19,23,29,31,37})
        if (n % p == 0) return n == p;
    Integer d = n - 1;
    unsigned s = 0;
    while (d % 2 == 0) { d /= 2; ++s; }
    // First seven prime bases suffice below 341550071728321.
    for (Integer a : std::array<Integer,7>{2,3,5,7,11,13,17}) {
        Integer x = power_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool passed = false;
        for (unsigned i = 1; i < s; ++i) {
            x = __uint128_t(x) * x % n;
            if (x == n - 1) {
                passed = true;
                break;
            }
        }
        if (!passed) return false;
    }
    return true;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    Integer p = std::stoull(argv[1]), bound = std::stoull(argv[2]);
    assert(p < bound && bound < 341550071728321ULL && prime(p));
    const Integer start = p;
    Integer added = 0, largest = 0, largest_from = 0;
    std::vector<Integer> offsets;
    for (Integer two = 2; two <= bound - start; two *= 2)
        for (Integer n = two; n <= bound - start; n *= 3) offsets.push_back(n);
    std::sort(offsets.begin(), offsets.end());
    if (p == 2 && bound >= 3) { p = 3; ++added; largest = 1; largest_from = 2; }
    for (;;) {
        auto next = std::find_if(offsets.begin(), offsets.end(),
            [&](Integer gap) { return gap <= bound - p && prime(p + gap); });
        if (next == offsets.end()) break;
        if (*next > largest) { largest = *next; largest_from = p; }
        p += *next;
        ++added;
    }
    std::cout << "start=" << start << " bound=" << bound << " added=" << added
              << " last=" << p << " maximum_gap=" << largest
              << " maximum_from=" << largest_from << '\n';
}
