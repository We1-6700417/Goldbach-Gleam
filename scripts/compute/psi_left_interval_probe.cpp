#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using I = int64_t;
using Wide = __int128;

constexpr I scale = I{1} << 50;

struct Bounds {
    Wide lo;
    Wide hi;
};

Wide ceil_div(Wide n, Wide d) {
    return (n + d - 1) / d;
}

// Enclose D log(u/v) by the positive atanh series where the omitted tail is < 1/D.
// For v <= u <= 2v, the default 20 terms give a tail of at most 3^-41.
Bounds log_unit(I u, I v, I terms = 20) {
    const I numerator = u - v;
    const I denominator = u + v;
    const Wide ylo = Wide{scale} * numerator / denominator;
    const Wide yhi = ceil_div(Wide{scale} * numerator, denominator);
    const Wide y2lo = ylo * ylo / scale;
    const Wide y2hi = ceil_div(yhi * yhi, scale);
    Wide plo = ylo, phi = yhi;
    Bounds result{0, 1};
    for (I k = 1; k < 2 * terms; k += 2) {
        result.lo += 2 * plo / k;
        result.hi += ceil_div(2 * phi, k);
        plo = plo * y2lo / scale;
        phi = ceil_div(phi * y2hi, scale);
    }
    return result;
}

Bounds log_scaled(I u, I v = 1) {
    I exponent = 0;
    while (v <= u / 2) {
        v *= 2;
        ++exponent;
    }
    static const Bounds log2 = log_unit(2, 1);
    const Bounds residual = log_unit(u, v);
    return {exponent * log2.lo + residual.lo, exponent * log2.hi + residual.hi};
}

Bounds log_factorial_from_scaled_log(I n, Bounds log_n) {
    // Robbins gives a positive Stirling remainder bounded by 1/(12n).
    // These rational fences for pi follow from the bounds in Mathlib.
    static const Wide half_log_2pi_lo = log_scaled(62831852, 10000000).lo / 2;
    static const Wide half_log_2pi_hi = ceil_div(log_scaled(62831854, 10000000).hi, 2);
    const Wide shift = Wide{scale} * n;
    const Wide twice_n_plus_one = 2 * Wide{n} + 1;
    return {twice_n_plus_one * log_n.lo / 2 - shift + half_log_2pi_lo,
            ceil_div(twice_n_plus_one * log_n.hi, 2) - shift + half_log_2pi_hi
              + ceil_div(scale, 12 * Wide{n})};
}

Bounds log_factorial_scaled(I n) {
    return log_factorial_from_scaled_log(n, log_scaled(n));
}

Bounds bucketed_log_scaled(I n) {
    constexpr I width = 1024;
    static const auto buckets = [] {
        std::array<Bounds, width> result{};
        for (I i = 0; i < width; ++i) result[i] = log_unit(width + i, width);
        return result;
    }();
    static const Bounds log2 = log_unit(2, 1);
    I exponent = 0, denominator = 1;
    while (denominator <= n / 2) {
        denominator *= 2;
        ++exponent;
    }
    const I bucket = width * n / denominator;
    const Bounds base = buckets[bucket - width];
    // The residual ratio is below 1 + 1/1024, so two terms suffice.
    const Bounds residual = log_unit(width * n, bucket * denominator, 2);
    return {exponent * log2.lo + base.lo + residual.lo,
            exponent * log2.hi + base.hi + residual.hi};
}

std::string integer_to_string(Wide n) {
    if (n == 0) return "0";
    bool negative = n < 0;
    if (negative) n = -n;
    std::string text;
    while (n != 0) {
        text.push_back(static_cast<char>('0' + n % 10));
        n /= 10;
    }
    if (negative) text.push_back('-');
    std::reverse(text.begin(), text.end());
    return text;
}

class MertensTable {
public:
    MertensTable(I target, I cutoff)
        : target_(target), cutoff_(std::min(cutoff, target)), prefix_(cutoff_ + 1),
          cache_(target / cutoff_ + 1), cached_(target / cutoff_ + 1) {
        std::vector<int8_t> mu(cutoff_ + 1);
        std::vector<bool> composite(cutoff_ + 1);
        std::vector<int32_t> primes;
        mu[1] = 1;
        prefix_[1] = 1;
        for (I n = 2; n <= cutoff_; ++n) {
            if (!composite[n]) {
                primes.push_back(static_cast<int32_t>(n));
                mu[n] = -1;
            }
            for (I p : primes) {
                I next = p * n;
                if (next > cutoff_) break;
                composite[next] = true;
                if (n % p == 0) break;
                mu[next] = -mu[n];
            }
            prefix_[n] = prefix_[n - 1] + mu[n];
        }
    }

    I sum(I n) {
        if (n <= cutoff_) return prefix_[n];
        // The large arguments all have the form floor(target_ / j).
        I index = target_ / n;
        if (cached_[index]) return cache_[index];
        I value = 1;
        for (I lo = 2, hi; lo <= n; lo = hi + 1) {
            I q = n / lo;
            hi = n / q;
            value -= (hi - lo + 1) * sum(q);
        }
        cache_[index] = value;
        cached_[index] = true;
        return value;
    }

private:
    I target_;
    I cutoff_;
    std::vector<int32_t> prefix_;
    std::vector<I> cache_;
    std::vector<bool> cached_;
};

Bounds psi_scaled(I n, I cutoff) {
    MertensTable table(n, cutoff);
    Bounds total{0, 0};
    // Möbius inversion of log(n!) = sum_{j<=n} psi(floor(n/j)).
    // Group adjacent indices with the same quotient and skip log(1!).
    for (I lo = 1, hi; lo <= n / 2; lo = hi + 1) {
        I q = n / lo;
        hi = n / q;
        I mu = table.sum(hi) - table.sum(lo - 1);
        if (mu == 0) continue;
        Bounds term = log_factorial_scaled(q);
        if (mu < 0) std::swap(term.lo, term.hi);
        total.lo += mu * term.lo;
        total.hi += mu * term.hi;
    }
    return total;
}

std::vector<int32_t> primes_through(int32_t n) {
    std::vector<bool> composite(n + 1);
    std::vector<int32_t> primes;
    for (int32_t p = 2; p <= n; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (I q = static_cast<I>(p) * p; q <= n; q += p) composite[q] = true;
    }
    return primes;
}

int32_t floor_sqrt(I n) {
    int32_t root = 1;
    while (root + 1 <= n / (root + 1)) ++root;
    return root;
}

Wide small_quotient_upper_by_parts(I n, I cutoff) {
    MertensTable table(n, cutoff);
    const I root = floor_sqrt(n);
    Wide total = 0;
    for (I q = 2; q <= root; ++q) {
        const I weight = table.sum(n / q);
        if (weight == 0) continue;
        const Bounds term = bucketed_log_scaled(q);
        total += weight * (weight > 0 ? term.hi : term.lo);
    }
    const I weight = -table.sum(n / (root + 1));
    const Bounds edge = log_factorial_from_scaled_log(root, bucketed_log_scaled(root));
    return total + weight * (weight > 0 ? edge.hi : edge.lo);
}

I count_segment(I left, I right, const std::vector<int32_t>& base_primes) {
    I lo = (left + 1) | 1;
    std::vector<uint8_t> composite((right - lo + 2) / 2);
    for (I p : base_primes) {
        if (p == 2) continue;
        if (p * p > right) break;
        I k = std::max(p * p, ((lo + p - 1) / p) * p);
        if ((k & 1) == 0) k += p;
        for (I q = (k - lo) / 2; q < static_cast<I>(composite.size()); q += p) composite[q] = 1;
    }
    I count = 0;
    for (auto marked : composite) count += 1 - marked;
    return count;
}

Wide interval_probe(I a, I b, I span, I cutoff) {
    const auto start = std::chrono::steady_clock::now();
    const Bounds base = psi_scaled(a, cutoff);
    double base_seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cerr << "log scale: " << scale << "  base psi(n)-n scaled interval: ["
              << integer_to_string(base.lo - Wide{scale} * a) << ','
              << integer_to_string(base.hi - Wide{scale} * a) << "]  baseline seconds: "
              << base_seconds << '\n';
    const auto primes = primes_through(floor_sqrt(b));
    std::vector<std::pair<I, Wide>> powers;
    for (I p : primes) {
        for (I q = p * p; q <= b;) {
            if (q > a) powers.emplace_back(q, log_scaled(p).hi);
            if (q > b / p) break;
            q *= p;
        }
    }
    std::sort(powers.begin(), powers.end());

    const auto sieve_start = std::chrono::steady_clock::now();
    I count = 0;
    std::size_t power_index = 0;
    Wide sum = 0;
    Wide max_error = base.hi - Wide{scale} * a;
    for (I left = a; left < b;) {
        I right = std::min(left + span, b);
        I local_count = count_segment(left, right, primes);
        count += local_count;
        // Using the right grid endpoint overestimates each theta contribution.
        sum += local_count * log_scaled(right).hi;
        while (power_index < powers.size() && powers[power_index].first <= right) {
            sum += powers[power_index++].second;
        }
        Wide error = base.hi - Wide{scale} * right + sum;
        max_error = std::max(max_error, error);
        std::cout << right << ',' << local_count << ',' << integer_to_string(error) << '\n';
        left = right;
    }
    double sieve_seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - sieve_start).count();
    std::cerr << "primes: " << count << "  prime powers: " << powers.size()
              << "  max endpoint error upper numerator: " << integer_to_string(max_error)
              << "  sieve seconds: " << sieve_seconds << '\n';
    return max_error;
}

bool trial_prime(I n, const std::vector<int32_t>& primes) {
    if (n < 2) return false;
    for (I p : primes) {
        if (p > n / p) break;
        if (n % p == 0) return false;
    }
    return true;
}

bool self_test() {
    const I right = 1010000000000;
    const int32_t root = floor_sqrt(right);
    const auto sieve_primes = primes_through(root);
    std::vector<int32_t> trial_primes;
    for (I p = 2; p <= root; ++p) {
        if (trial_prime(p, trial_primes)) trial_primes.push_back(static_cast<int32_t>(p));
    }
    if (sieve_primes != trial_primes) return false;
    for (I n : {I{2}, I{17}, I{63}, I{300}, I{4096}, I{100000}}) {
        Bounds direct{0, 0};
        for (I p : trial_primes) {
            if (p > n) break;
            Bounds log_p = log_scaled(p);
            for (I power = p; power <= n;) {
                direct.lo += log_p.lo;
                direct.hi += log_p.hi;
                if (power > n / p) break;
                power *= p;
            }
        }
        Bounds grouped = psi_scaled(n, std::max<I>(2, floor_sqrt(n)));
        if (direct.lo < grouped.lo || grouped.hi < direct.hi) return false;
    }
    for (I left : {I{1000000000000}, I{1001879990000}, I{1009999980000}}) {
        I trial_count = 0;
        const I right = left + 20000;
        for (I j = left + 1; j <= right; ++j) trial_count += trial_prime(j, trial_primes);
        if (count_segment(left, right, sieve_primes) != trial_count) return false;
    }
    std::cerr << "Self-test passed for six direct psi sums and three high trial-division blocks.\n";
    return true;
}

Wide large_quotient_upper(I n, I lo, I hi) {
    MertensTable table(hi, hi);
    Wide total = 0;
    for (I d = lo + 1; d <= hi; ++d) {
        const I weight = table.sum(d) - table.sum(d - 1);
        if (weight == 0) continue;
        const Bounds term = log_factorial_scaled(n / d);
        total += weight * (weight > 0 ? term.hi : term.lo);
    }
    return total;
}

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        return self_test() ? EXIT_SUCCESS : EXIT_FAILURE;
    }
    if (argc == 2 && std::string(argv[1]) == "--check-left") {
        const Wide upper = interval_probe(1000000000000, 1010000000000, 4000000, 50000000);
        if (upper > Wide{1716000} * scale) return EXIT_FAILURE;
        std::cerr << "Every endpoint upper error is at most 1,716,000.\n";
        return EXIT_SUCCESS;
    }
    if (argc == 5 && std::string(argv[1]) == "--large-block") {
        const I n = std::stoll(argv[2]);
        const I lo = std::stoll(argv[3]);
        const I hi = std::stoll(argv[4]);
        if (n < 2 || n > 10000000000000 || lo < 0 || hi < 1 || lo > hi ||
            hi > n / (I{1} + floor_sqrt(n))) return EXIT_FAILURE;
        std::cout << integer_to_string(large_quotient_upper(n, lo, hi)) << '\n';
        return EXIT_SUCCESS;
    }
    if (argc == 4 && std::string(argv[1]) == "--small-parts") {
        const I n = std::stoll(argv[2]);
        const I cutoff = std::stoll(argv[3]);
        if (n < 2 || n > 10000000000000 || cutoff < 2 || cutoff > 100000000 ||
            cutoff < floor_sqrt(n)) return EXIT_FAILURE;
        std::cout << integer_to_string(small_quotient_upper_by_parts(n, cutoff)) << '\n';
        return EXIT_SUCCESS;
    }
    if (argc != 5) return EXIT_FAILURE;
    const I a = std::stoll(argv[1]);
    const I b = std::stoll(argv[2]);
    const I span = std::stoll(argv[3]);
    const I cutoff = std::stoll(argv[4]);
    if (a < 2 || b < a || b > 10000000000000 || span <= 0 || span > 1000000000 ||
        cutoff < 2 || cutoff > 100000000 || cutoff < a / cutoff) return EXIT_FAILURE;
    interval_probe(a, b, span, cutoff);
}
