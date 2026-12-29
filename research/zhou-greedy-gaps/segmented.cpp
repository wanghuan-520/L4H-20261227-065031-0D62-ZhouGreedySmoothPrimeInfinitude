#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;

std::vector<Integer> small_primes(Integer maximum) {
    Integer root = 1;
    while (root + 1 <= maximum / (root + 1)) ++root;
    std::vector<bool> composite(root + 1);
    std::vector<Integer> primes;
    for (Integer p = 2; p <= root; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        if (p <= root / p)
            for (Integer q = p * p; q <= root; q += p) composite[q] = true;
    }
    return primes;
}

bool prime(Integer n, const std::vector<Integer>& primes) {
    if (n < 2) return false;
    for (Integer p : primes) {
        if (p > n / p) break;
        if (n % p == 0) return false;
    }
    return true;
}

bool smooth(Integer n) {
    if (n == 0) return false;
    while (n % 2 == 0) n /= 2;
    while (n % 3 == 0) n /= 3;
    return n == 1;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    Integer start = std::stoull(argv[1]), maximum = std::stoull(argv[2]);
    assert(2 <= start && start <= maximum && maximum < (Integer{1} << 40));
    auto primes = small_primes(maximum);
    assert(prime(start, primes));
    Integer previous = start, added = 0, greatest = 0, greatest_from = 0;
    constexpr Integer segment_odds = 1 << 20;
    std::vector<unsigned char> composite(segment_odds);
    for (Integer first = (start + 1) | 1; first <= maximum; first += 2 * segment_odds) {
        Integer size = std::min(segment_odds, (maximum - first) / 2 + 1);
        Integer last = first + 2 * (size - 1);
        std::fill(composite.begin(), composite.begin() + size, 0);
        for (Integer p : primes) {
            if (p == 2) continue;
            if (p > last / p) break;
            Integer mark = std::max(p * p, ((first + p - 1) / p) * p);
            if (mark % 2 == 0) mark += p;
            for (Integer i = (mark - first) / 2; i < size; i += p)
                composite[i] = 1;
        }
        for (Integer i = 0; i < size; ++i) {
            if (composite[i]) continue;
            Integer q = first + 2 * i;
            Integer gap = q - previous;
            if (!smooth(gap)) continue;
            if (gap > greatest) {
                greatest = gap;
                greatest_from = previous;
            }
            previous = q;
            ++added;
        }
    }
    std::cout << "start=" << start << " bound=" << maximum << " added=" << added
              << " last=" << previous << " maximum_gap=" << greatest
              << " maximum_from=" << greatest_from << '\n';
}
