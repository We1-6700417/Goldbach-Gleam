// Build with g++ -std=c++17 -O3 -march=native -Wall -Wextra -static -pthread.
// The adaptive grid uses the existing integer anchor and outward-rounded logs.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main psi_left_interval_cli
#include "psi_left_interval_probe.cpp"
#undef main
#pragma GCC diagnostic pop

#include <array>
#include <atomic>
#include <cstring>
#include <future>
#include <thread>

namespace {

constexpr I lower = 1000000000000;
constexpr I upper = 10000000000000;
constexpr I mesh_divisor = 200000;
constexpr I pre_period = 7 * 11 * 13 * 17;
constexpr std::array<int, 8> residues{1, 7, 11, 13, 17, 19, 23, 29};
constexpr std::array<int, 8> steps{6, 4, 2, 4, 2, 4, 6, 2};

struct Wheel {
    // Position of each residue in the wheel and which checks to apply at the edges.
    std::array<int, 30> index{};
    std::array<int, 30> advance{};
    std::array<uint8_t, 30> through{};
    // Two copies permit any contiguous period to be copied without splitting it.
    std::array<uint8_t, 2 * pre_period> pre_sieve{};

    Wheel() {
        uint8_t seen = 0;
        for (int r = 0; r < 30; ++r) {
            auto next = std::lower_bound(residues.begin(), residues.end(), r);
            const bool exact = next != residues.end() && *next == r;
            if (exact) seen |= 1 << (next - residues.begin());
            through[r] = seen;
            if (next == residues.end()) {
                index[r] = 0;
                advance[r] = 31 - r;
            } else {
                index[r] = static_cast<int>(next - residues.begin());
                advance[r] = *next - r;
            }
        }
        for (I block = 0; block < pre_period; ++block) {
            uint8_t survivors = 0;
            for (int i = 0; i < 8; ++i) {
                I n = 30 * block + residues[i];
                if (n % 7 && n % 11 && n % 13 && n % 17) survivors |= 1 << i;
            }
            pre_sieve[block] = pre_sieve[block + pre_period] = survivors;
        }
    }
};

struct WheelPrime {
    I prime;
    std::array<uint8_t, 8> erase;
    std::array<int32_t, 8> jump;
};

std::vector<WheelPrime> strike_tables(const std::vector<int32_t>& primes, const Wheel& wheel) {
    std::vector<WheelPrime> tables;
    for (I p : primes) {
        if (p <= 17) continue;
        WheelPrime table{p, {}, {}};
        for (int i = 0; i < 8; ++i) {
            const int residue = p * residues[i] % 30;
            table.erase[i] = static_cast<uint8_t>(~(1 << wheel.index[residue]));
            table.jump[i] = (residue + p * steps[i]) / 30;
        }
        tables.push_back(table);
    }
    return tables;
}

I wheel_count(I left, I right, const Wheel& wheel, const std::vector<WheelPrime>& tables,
              std::vector<uint8_t>& flags) {
    const I first = left / 30;
    const I size = right / 30 - first + 1;
    flags.resize(size);
    const uint8_t* pattern = wheel.pre_sieve.data() + first % pre_period;
    for (I pos = 0; pos < size; pos += pre_period) {
        std::memcpy(flags.data() + pos, pattern, std::min(pre_period, size - pos));
    }

    for (const auto& table : tables) {
        const I p = table.prime;
        if (p * p > right) break;
        I multiplier = std::max(p, (30 * first + p - 1) / p);
        const int start = multiplier % 30;
        multiplier += wheel.advance[start];
        I pos = p * multiplier / 30 - first;
        int phase = wheel.index[start];
        while (pos < size) {
            flags[pos] &= table.erase[phase];
            pos += table.jump[phase];
            phase = (phase + 1) & 7;
        }
    }
    flags.front() &= static_cast<uint8_t>(~wheel.through[left % 30]);
    flags.back() &= wheel.through[right % 30];

    I count = 0;
    I pos = 0;
    for (; pos + 8 <= size; pos += 8) {
        uint64_t word;
        std::memcpy(&word, flags.data() + pos, sizeof(word));
        count += __builtin_popcountll(word);
    }
    for (; pos < size; ++pos) count += __builtin_popcount(flags[pos]);
    return count;
}

struct Cell {
    I left;
    I right;
    I count;
};

void fill_counts(std::vector<Cell>& cells, unsigned jobs, const Wheel& wheel,
                 const std::vector<WheelPrime>& tables) {
    std::atomic<std::size_t> next{0};
    std::vector<std::thread> workers;
    for (unsigned i = 0; i < jobs; ++i) {
        workers.emplace_back([&] {
            std::vector<uint8_t> flags;
            for (auto j = next.fetch_add(1); j < cells.size(); j = next.fetch_add(1)) {
                auto& cell = cells[j];
                cell.count = wheel_count(cell.left, cell.right, wheel, tables, flags);
            }
        });
    }
    for (auto& worker : workers) worker.join();
}

bool check_wheel() {
    const auto primes = primes_through(floor_sqrt(upper));
    const Wheel wheel;
    const auto tables = strike_tables(primes, wheel);
    std::vector<uint8_t> flags;
    for (I base : {lower, upper - 100000000, lower + 30 * pre_period - 30}) {
        for (I width : {I{1}, I{29}, I{30}, I{31}, I{20000}, I{4000000}}) {
            I a = base + (width % 29);
            I b = a + width;
            if (wheel_count(a, b, wheel, tables, flags) != count_segment(a, b, primes)) {
                std::cerr << "Prime count mismatch on (" << a << ',' << b << "].\n";
                return false;
            }
        }
    }
    std::cerr << "Wheel matched the odd sieve on all 18 test intervals.\n";
    return true;
}

bool sweep(I a, I b, unsigned jobs, bool csv) {
    const auto start = std::chrono::steady_clock::now();
    auto anchor = std::async(std::launch::async, [a] { return psi_scaled(a, 50000000).hi; });
    const auto primes = primes_through(floor_sqrt(b));
    const Wheel wheel;
    const auto tables = strike_tables(primes, wheel);
    std::vector<std::pair<I, Wide>> powers;
    for (I p : primes) {
        for (I q = p * p; q <= b;) {
            if (q > a) powers.emplace_back(q, log_scaled(p).hi);
            if (q > b / p) break;
            q *= p;
        }
    }
    std::sort(powers.begin(), powers.end());

    I cursor = a;
    std::vector<Cell> cells;
    const std::size_t batch_size = 256;
    std::size_t count = 0;
    std::size_t power = 0;
    std::size_t completed = 0;
    Wide psi = 0;
    Wide margin = 0;
    I worst_left = 0;
    I root = floor_sqrt(a);
    while (cursor < b) {
        cells.clear();
        while (cells.size() < batch_size && cursor < b) {
            I right = std::min(cursor + cursor / mesh_divisor, b);
            cells.push_back({cursor, right, 0});
            cursor = right;
        }
        fill_counts(cells, jobs, wheel, tables);
        if (completed == 0) {
            psi = anchor.get();
            std::cerr << "Anchor upper for D*(psi(a)-a): "
                      << integer_to_string(psi - Wide{scale} * a) << '\n';
        }
        for (const Cell& cell : cells) {
            count += cell.count;
            psi += cell.count * log_scaled(cell.right).hi;
            while (power < powers.size() && powers[power].first <= cell.right) {
                psi += powers[power++].second;
            }
            const I left = cell.left;
            while ((root + 1) * (root + 1) <= left) ++root;
            const Wide budget = Wide{scale} * (6836 * left - 1120000000LL * (root + 1));
            const Wide error = psi - Wide{scale} * left;
            const Wide slack = budget - 1000000000 * error;
            if (csv) {
                std::cout << left << ',' << cell.right << ',' << cell.count << ','
                          << integer_to_string(psi) << '\n';
            }
            if (slack < 0) {
                std::cerr << "The endpoint test failed on [" << left << ',' << cell.right << "].\n";
                return false;
            }
            if (completed++ == 0 || slack < margin) {
                margin = slack;
                worst_left = left;
            }
        }
    }
    const double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cerr << "Checked [" << a << ',' << b << "] in " << seconds << " seconds.\n"
              << "Cells: " << completed << "  primes: " << count << "  higher prime powers: " << power << '\n'
              << "Least slack, rounded down: " << integer_to_string(margin / (Wide{scale} * 1000000000))
              << " at left endpoint " << worst_left << '\n';
    return true;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--self-test") return check_wheel() ? EXIT_SUCCESS : EXIT_FAILURE;
    if (argc != 4 && argc != 5) {
        std::cerr << "Usage: mertens_adaptive_sweep lower upper threads [--csv]\n";
        return EXIT_FAILURE;
    }
    const I a = std::stoll(argv[1]);
    const I b = std::stoll(argv[2]);
    const int workers = std::stoi(argv[3]);
    const bool csv = argc == 5 && std::string(argv[4]) == "--csv";
    if (a < lower || b > upper || a >= b || workers < 1 || workers > 64 || (argc == 5 && !csv)) {
        return EXIT_FAILURE;
    }
    return sweep(a, b, static_cast<unsigned>(workers), csv) ? EXIT_SUCCESS : EXIT_FAILURE;
}
