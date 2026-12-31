// CppCompleteGuide.cpp
// A single-file C++17 learning library. Compile with:
//   g++ -std=c++17 -Wall -Wextra -pedantic CppCompleteGuide.cpp -o guide
// Run `guide --list` to see demonstrations, or `guide <topic>` to run one.

#include <algorithm>
#include <array>
#include <cassert>
#include <cctype>
#include <chrono>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <exception>
#include <functional>
#include <iomanip>
#include <iterator>
#include <iostream>
#include <limits>
#include <list>
#include <map>
#include <memory>
#include <numeric>
#include <optional>
#include <queue>
#include <set>
#include <sstream>
#include <stack>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace guide {

using i64 = std::int64_t;
using u64 = std::uint64_t;
using Ints = std::vector<int>;

// -----------------------------------------------------------------------------
// 01. Basic expressions, input validation, and small mathematical programs
// -----------------------------------------------------------------------------
namespace basics {

enum class Parity { even, odd };

inline Parity parity(int value) noexcept {
    return value % 2 == 0 ? Parity::even : Parity::odd;
}

inline int sign_of(int value) noexcept {
    return (value > 0) - (value < 0);
}

inline bool is_leap_year(int year) {
    if (year < 1) throw std::invalid_argument("year must be positive");
    return year % 400 == 0 || (year % 4 == 0 && year % 100 != 0);
}

inline std::optional<int> max_of_three(int a, int b, int c) noexcept {
    return std::max({a, b, c});
}

inline long long arithmetic_sum(long long first, long long last) {
    if (last < first) return 0;
    const long long count = last - first + 1;
    return count * (first + last) / 2;
}

inline long long integer_power(long long base, unsigned exponent) {
    long long result = 1;
    while (exponent != 0) {
        if (exponent & 1U) result *= base;
        exponent >>= 1U;
        if (exponent != 0) base *= base;
    }
    return result;
}

inline std::optional<double> divide(double numerator, double denominator) {
    if (denominator == 0.0) return std::nullopt;
    return numerator / denominator;
}

inline std::string multiplication_table(int value, int through = 10) {
    if (through < 0) throw std::invalid_argument("table limit cannot be negative");
    std::ostringstream out;
    for (int multiplier = 1; multiplier <= through; ++multiplier)
        out << value << " x " << multiplier << " = " << value * multiplier << '\n';
    return out.str();
}

inline std::string classify_triangle(double a, double b, double c) {
    if (a <= 0 || b <= 0 || c <= 0 || a + b <= c || a + c <= b || b + c <= a)
        return "invalid";
    if (a == b && b == c) return "equilateral";
    if (a == b || b == c || a == c) return "isosceles";
    return "scalene";
}

inline double circle_area(double radius) {
    if (radius < 0) throw std::invalid_argument("radius cannot be negative");
    constexpr double pi = 3.14159265358979323846;
    return pi * radius * radius;
}

inline double celsius_to_fahrenheit(double celsius) noexcept {
    return celsius * 9.0 / 5.0 + 32.0;
}

inline double fahrenheit_to_celsius(double fahrenheit) noexcept {
    return (fahrenheit - 32.0) * 5.0 / 9.0;
}

inline bool is_vowel(char ch) noexcept {
    ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    return ch == 'a' || ch == 'e' || ch == 'i' || ch == 'o' || ch == 'u';
}

inline std::string grade_from_percentage(double percentage) {
    if (percentage < 0 || percentage > 100)
        throw std::out_of_range("percentage must be in [0, 100]");
    if (percentage >= 90) return "A";
    if (percentage >= 80) return "B";
    if (percentage >= 70) return "C";
    if (percentage >= 60) return "D";
    if (percentage >= 40) return "E";
    return "F";
}

inline std::optional<int> parse_int(std::string_view text) {
    int result{};
    const auto parsed = std::from_chars(text.data(), text.data() + text.size(), result);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size())
        return std::nullopt;
    return result;
}

inline std::vector<std::string> split_words(std::string_view sentence) {
    std::istringstream input{std::string(sentence)};
    std::vector<std::string> words;
    for (std::string word; input >> word;) words.push_back(std::move(word));
    return words;
}

inline void demo(std::ostream& out) {
    out << "even? " << (parity(42) == Parity::even) << '\n';
    out << "leap year 2024? " << is_leap_year(2024) << '\n';
    out << "grade for 86: " << grade_from_percentage(86) << '\n';
    out << "area of radius 3: " << circle_area(3) << '\n';
}

} // namespace basics

// -----------------------------------------------------------------------------
// 02. Loops, digit processing, number theory, and mathematical exercises
// -----------------------------------------------------------------------------
namespace mathematics {

inline u64 gcd_iterative(u64 a, u64 b) noexcept {
    while (b != 0) {
        const u64 remainder = a % b;
        a = b;
        b = remainder;
    }
    return a;
}

inline u64 gcd_recursive(u64 a, u64 b) noexcept {
    return b == 0 ? a : gcd_recursive(b, a % b);
}

inline u64 lcm(u64 a, u64 b) {
    if (a == 0 || b == 0) return 0;
    const u64 reduced = a / gcd_iterative(a, b);
    if (reduced > std::numeric_limits<u64>::max() / b)
        throw std::overflow_error("lcm overflow");
    return reduced * b;
}

inline bool is_prime_trial_division(u64 n) noexcept {
    if (n < 2) return false;
    if (n % 2 == 0) return n == 2;
    for (u64 divisor = 3; divisor <= n / divisor; divisor += 2)
        if (n % divisor == 0) return false;
    return true;
}

inline std::vector<bool> sieve_of_eratosthenes(std::size_t limit) {
    std::vector<bool> prime(limit + 1, true);
    if (limit >= 0) prime[0] = false;
    if (limit >= 1) prime[1] = false;
    for (std::size_t p = 2; p <= limit / p; ++p) {
        if (!prime[p]) continue;
        for (std::size_t multiple = p * p; multiple <= limit; multiple += p)
            prime[multiple] = false;
    }
    return prime;
}

inline std::vector<u64> prime_factors(u64 value) {
    if (value < 2) return {};
    std::vector<u64> factors;
    for (u64 divisor = 2; divisor <= value / divisor; ++divisor) {
        while (value % divisor == 0) {
            factors.push_back(divisor);
            value /= divisor;
        }
    }
    if (value > 1) factors.push_back(value);
    return factors;
}

inline u64 factorial_iterative(unsigned n) {
    u64 answer = 1;
    for (unsigned factor = 2; factor <= n; ++factor) {
        if (answer > std::numeric_limits<u64>::max() / factor)
            throw std::overflow_error("factorial does not fit in uint64_t");
        answer *= factor;
    }
    return answer;
}

inline u64 factorial_recursive(unsigned n) {
    if (n < 2) return 1;
    if (n > 20) throw std::overflow_error("factorial does not fit in uint64_t");
    return n * factorial_recursive(n - 1);
}

inline u64 fibonacci_iterative(unsigned n) {
    if (n > 93) throw std::overflow_error("Fibonacci value does not fit in uint64_t");
    u64 previous = 0, current = 1;
    for (unsigned index = 0; index < n; ++index) {
        const u64 next = previous + current;
        previous = current;
        current = next;
    }
    return previous;
}

inline u64 fibonacci_memoized(unsigned n) {
    if (n > 93) throw std::overflow_error("Fibonacci value does not fit in uint64_t");
    std::vector<u64> memo(n + 1, 0);
    if (n > 0) memo[1] = 1;
    for (unsigned i = 2; i <= n; ++i) memo[i] = memo[i - 1] + memo[i - 2];
    return memo[n];
}

inline unsigned digit_count(u64 value) noexcept {
    unsigned digits = 1;
    while (value >= 10) {
        value /= 10;
        ++digits;
    }
    return digits;
}

inline u64 reverse_digits(u64 value) {
    u64 reversed = 0;
    while (value != 0) {
        const u64 digit = value % 10;
        if (reversed > (std::numeric_limits<u64>::max() - digit) / 10)
            throw std::overflow_error("reversed number overflow");
        reversed = reversed * 10 + digit;
        value /= 10;
    }
    return reversed;
}

inline bool is_palindrome_number(u64 value) {
    return value == reverse_digits(value);
}

inline u64 sum_digits(u64 value) noexcept {
    u64 sum = 0;
    while (value != 0) {
        sum += value % 10;
        value /= 10;
    }
    return sum;
}

inline bool is_armstrong(u64 value) {
    const unsigned digits = digit_count(value);
    u64 remaining = value, sum = 0;
    do {
        const u64 digit = remaining % 10;
        u64 power = 1;
        for (unsigned i = 0; i < digits; ++i) power *= digit;
        sum += power;
        remaining /= 10;
    } while (remaining != 0);
    return sum == value;
}

inline bool is_perfect_number(u64 value) {
    if (value < 2) return false;
    u64 sum = 1;
    for (u64 divisor = 2; divisor <= value / divisor; ++divisor) {
        if (value % divisor != 0) continue;
        sum += divisor;
        if (divisor != value / divisor) sum += value / divisor;
    }
    return sum == value;
}

inline std::vector<u64> divisors(u64 value) {
    if (value == 0) throw std::invalid_argument("zero has infinitely many divisors");
    std::vector<u64> low, high;
    for (u64 d = 1; d <= value / d; ++d) {
        if (value % d != 0) continue;
        low.push_back(d);
        if (d != value / d) high.push_back(value / d);
    }
    low.insert(low.end(), high.rbegin(), high.rend());
    return low;
}

inline std::vector<std::pair<u64, unsigned>> factorization(u64 value) {
    std::vector<std::pair<u64, unsigned>> result;
    for (u64 factor : prime_factors(value)) {
        if (result.empty() || result.back().first != factor) result.emplace_back(factor, 1);
        else ++result.back().second;
    }
    return result;
}

inline int compare_fractions(long long a, long long b, long long c, long long d) {
    if (b == 0 || d == 0) throw std::invalid_argument("denominator cannot be zero");
    const long double first = static_cast<long double>(a) / b;
    const long double second = static_cast<long double>(c) / d;
    return (first > second) - (first < second);
}

inline std::vector<unsigned> pascal_row(unsigned row) {
    std::vector<unsigned> values(row + 1, 1);
    for (unsigned column = 1; column < row; ++column)
        values[column] = values[column - 1] * (row - column + 1) / column;
    return values;
}

inline std::string decimal_to_binary(u64 value) {
    if (value == 0) return "0";
    std::string digits;
    while (value != 0) {
        digits.push_back(static_cast<char>('0' + value % 2));
        value /= 2;
    }
    std::reverse(digits.begin(), digits.end());
    return digits;
}

inline u64 binary_to_decimal(std::string_view bits) {
    if (bits.empty()) throw std::invalid_argument("binary string cannot be empty");
    u64 value = 0;
    for (char bit : bits) {
        if (bit != '0' && bit != '1') throw std::invalid_argument("invalid binary digit");
        if (value > (std::numeric_limits<u64>::max() - (bit - '0')) / 2)
            throw std::overflow_error("binary value overflow");
        value = value * 2 + static_cast<unsigned>(bit - '0');
    }
    return value;
}

inline void demo(std::ostream& out) {
    out << "primes <= 30:";
    const auto prime = sieve_of_eratosthenes(30);
    for (std::size_t i = 2; i < prime.size(); ++i) if (prime[i]) out << ' ' << i;
    out << "\nprime factors of 360:";
    for (auto factor : prime_factors(360)) out << ' ' << factor;
    out << "\nF(40) = " << fibonacci_iterative(40) << '\n';
}

} // namespace mathematics

// -----------------------------------------------------------------------------
// 03. Pattern printing. Functions return strings so they are easy to reuse.
// -----------------------------------------------------------------------------
namespace patterns {

inline std::string rectangle(std::size_t rows, std::size_t columns, char fill = '*') {
    std::ostringstream out;
    for (std::size_t row = 0; row < rows; ++row) {
        for (std::size_t column = 0; column < columns; ++column) out << fill;
        out << '\n';
    }
    return out.str();
}

inline std::string right_triangle(std::size_t height, char fill = '*') {
    std::ostringstream out;
    for (std::size_t row = 1; row <= height; ++row) {
        for (std::size_t column = 0; column < row; ++column) out << fill;
        out << '\n';
    }
    return out.str();
}

inline std::string inverted_triangle(std::size_t height, char fill = '*') {
    std::ostringstream out;
    for (std::size_t row = height; row > 0; --row) {
        for (std::size_t column = 0; column < row; ++column) out << fill;
        out << '\n';
    }
    return out.str();
}

inline std::string centered_pyramid(std::size_t height, char fill = '*') {
    std::ostringstream out;
    for (std::size_t row = 1; row <= height; ++row) {
        out << std::string(height - row, ' ');
        for (std::size_t column = 0; column < row * 2 - 1; ++column) out << fill;
        out << '\n';
    }
    return out.str();
}

inline std::string hollow_rectangle(std::size_t rows, std::size_t columns, char fill = '*') {
    std::ostringstream out;
    for (std::size_t row = 0; row < rows; ++row) {
        for (std::size_t column = 0; column < columns; ++column) {
            const bool edge = row == 0 || column == 0 || row + 1 == rows || column + 1 == columns;
            out << (edge ? fill : ' ');
        }
        out << '\n';
    }
    return out.str();
}

inline std::string diamond(std::size_t radius, char fill = '*') {
    std::ostringstream out;
    if (radius == 0) return "";
    for (std::size_t row = 1; row <= radius; ++row) {
        out << std::string(radius - row, ' ');
        out << std::string(row * 2 - 1, fill) << '\n';
    }
    for (std::size_t row = radius - 1; row > 0; --row) {
        out << std::string(radius - row, ' ');
        out << std::string(row * 2 - 1, fill) << '\n';
    }
    return out.str();
}

inline std::string number_triangle(std::size_t rows) {
    std::ostringstream out;
    for (std::size_t row = 1; row <= rows; ++row) {
        for (std::size_t column = 1; column <= row; ++column) out << column << ' ';
        out << '\n';
    }
    return out.str();
}

inline std::string floyd_triangle(std::size_t rows) {
    std::ostringstream out;
    std::size_t value = 1;
    for (std::size_t row = 1; row <= rows; ++row) {
        for (std::size_t column = 0; column < row; ++column) out << value++ << ' ';
        out << '\n';
    }
    return out.str();
}

inline std::string checkerboard(std::size_t rows, std::size_t columns, char a = '#', char b = '.') {
    std::ostringstream out;
    for (std::size_t row = 0; row < rows; ++row) {
        for (std::size_t column = 0; column < columns; ++column)
            out << ((row + column) % 2 == 0 ? a : b);
        out << '\n';
    }
    return out.str();
}

inline std::string alphabet_triangle(std::size_t rows) {
    if (rows > 26) throw std::out_of_range("at most 26 alphabet rows");
    std::ostringstream out;
    for (std::size_t row = 0; row < rows; ++row) {
        for (std::size_t column = 0; column <= row; ++column)
            out << static_cast<char>('A' + column) << ' ';
        out << '\n';
    }
    return out.str();
}

inline void demo(std::ostream& out) {
    out << centered_pyramid(5) << diamond(4) << floyd_triangle(4);
}

} // namespace patterns

// -----------------------------------------------------------------------------
// 04. Arrays, vectors, and sequence algorithms
// -----------------------------------------------------------------------------
namespace sequences {

template <class T>
T sum(const std::vector<T>& values) {
    return std::accumulate(values.begin(), values.end(), T{});
}

template <class T>
double mean(const std::vector<T>& values) {
    if (values.empty()) throw std::invalid_argument("mean of empty sequence");
    return static_cast<double>(sum(values)) / static_cast<double>(values.size());
}

template <class T>
std::optional<T> second_largest_distinct(const std::vector<T>& values) {
    std::optional<T> largest, second;
    for (const T& value : values) {
        if (!largest || value > *largest) {
            second = largest;
            largest = value;
        } else if (value != *largest && (!second || value > *second)) {
            second = value;
        }
    }
    return second;
}

template <class T>
void reverse_in_place(std::vector<T>& values) {
    std::reverse(values.begin(), values.end());
}

template <class T>
std::vector<T> rotate_left(const std::vector<T>& values, std::size_t amount) {
    if (values.empty()) return {};
    amount %= values.size();
    std::vector<T> result;
    result.reserve(values.size());
    result.insert(result.end(), values.begin() + static_cast<std::ptrdiff_t>(amount), values.end());
    result.insert(result.end(), values.begin(), values.begin() + static_cast<std::ptrdiff_t>(amount));
    return result;
}

template <class T>
std::vector<T> rotate_right(const std::vector<T>& values, std::size_t amount) {
    if (values.empty()) return {};
    amount %= values.size();
    return rotate_left(values, values.size() - amount);
}

template <class T>
std::vector<T> unique_preserving_order(const std::vector<T>& values) {
    std::unordered_set<T> seen;
    std::vector<T> result;
    for (const T& value : values)
        if (seen.insert(value).second) result.push_back(value);
    return result;
}

template <class T>
std::vector<T> intersection_sorted(const std::vector<T>& left, const std::vector<T>& right) {
    std::vector<T> result;
    std::set_intersection(left.begin(), left.end(), right.begin(), right.end(),
                          std::back_inserter(result));
    return result;
}

template <class T>
std::vector<T> merge_sorted(const std::vector<T>& left, const std::vector<T>& right) {
    std::vector<T> result;
    result.reserve(left.size() + right.size());
    std::merge(left.begin(), left.end(), right.begin(), right.end(), std::back_inserter(result));
    return result;
}

inline std::vector<std::size_t> prefix_sums(const std::vector<int>& values) {
    std::vector<std::size_t> prefix(values.size() + 1, 0);
    for (std::size_t i = 0; i < values.size(); ++i)
        prefix[i + 1] = prefix[i] + static_cast<std::size_t>(values[i]);
    return prefix;
}

inline std::optional<std::pair<std::size_t, std::size_t>> two_sum_indices(
    const std::vector<int>& values, int target) {
    std::unordered_map<int, std::size_t> first_index;
    for (std::size_t i = 0; i < values.size(); ++i) {
        const long long complement = static_cast<long long>(target) - values[i];
        if (complement >= std::numeric_limits<int>::min() &&
            complement <= std::numeric_limits<int>::max()) {
            const auto found = first_index.find(static_cast<int>(complement));
            if (found != first_index.end()) return std::pair{found->second, i};
        }
        first_index.emplace(values[i], i);
    }
    return std::nullopt;
}

inline std::vector<int> move_zeroes_to_end(std::vector<int> values) {
    auto destination = values.begin();
    for (auto current = values.begin(); current != values.end(); ++current)
        if (*current != 0) *destination++ = *current;
    std::fill(destination, values.end(), 0);
    return values;
}

inline std::vector<int> frequencies(const std::vector<int>& values) {
    std::map<int, int> counts;
    for (int value : values) ++counts[value];
    std::vector<int> result;
    result.reserve(counts.size());
    for (const auto& [value, count] : counts) {
        (void)value;
        result.push_back(count);
    }
    return result;
}

inline std::vector<int> leaders_from_right(const std::vector<int>& values) {
    std::vector<int> leaders;
    int greatest = std::numeric_limits<int>::min();
    for (auto it = values.rbegin(); it != values.rend(); ++it) {
        if (*it >= greatest) {
            leaders.push_back(*it);
            greatest = *it;
        }
    }
    std::reverse(leaders.begin(), leaders.end());
    return leaders;
}

inline std::size_t longest_increasing_contiguous_run(const std::vector<int>& values) {
    if (values.empty()) return 0;
    std::size_t best = 1, current = 1;
    for (std::size_t i = 1; i < values.size(); ++i) {
        current = values[i] > values[i - 1] ? current + 1 : 1;
        best = std::max(best, current);
    }
    return best;
}

inline long long maximum_subarray_sum(const std::vector<int>& values) {
    if (values.empty()) throw std::invalid_argument("maximum subarray of empty sequence");
    long long ending_here = values.front(), best = ending_here;
    for (std::size_t i = 1; i < values.size(); ++i) {
        ending_here = std::max<long long>(values[i], ending_here + values[i]);
        best = std::max(best, ending_here);
    }
    return best;
}

inline std::vector<int> product_except_self(const std::vector<int>& values) {
    std::vector<int> result(values.size(), 1);
    int prefix = 1;
    for (std::size_t i = 0; i < values.size(); ++i) {
        result[i] = prefix;
        prefix *= values[i];
    }
    int suffix = 1;
    for (std::size_t i = values.size(); i-- > 0;) {
        result[i] *= suffix;
        suffix *= values[i];
    }
    return result;
}

inline std::vector<std::vector<int>> transpose(const std::vector<std::vector<int>>& matrix) {
    if (matrix.empty()) return {};
    const std::size_t columns = matrix.front().size();
    for (const auto& row : matrix)
        if (row.size() != columns) throw std::invalid_argument("matrix must be rectangular");
    std::vector<std::vector<int>> result(columns, std::vector<int>(matrix.size()));
    for (std::size_t row = 0; row < matrix.size(); ++row)
        for (std::size_t column = 0; column < columns; ++column)
            result[column][row] = matrix[row][column];
    return result;
}

inline std::vector<int> spiral_order(const std::vector<std::vector<int>>& matrix) {
    if (matrix.empty() || matrix.front().empty()) return {};
    const std::size_t rows = matrix.size(), columns = matrix.front().size();
    for (const auto& row : matrix)
        if (row.size() != columns) throw std::invalid_argument("matrix must be rectangular");
    std::vector<int> result;
    result.reserve(rows * columns);
    std::ptrdiff_t top = 0, bottom = static_cast<std::ptrdiff_t>(rows) - 1;
    std::ptrdiff_t left = 0, right = static_cast<std::ptrdiff_t>(columns) - 1;
    while (top <= bottom && left <= right) {
        for (std::ptrdiff_t column = left; column <= right; ++column)
            result.push_back(matrix[static_cast<std::size_t>(top)][static_cast<std::size_t>(column)]);
        ++top;
        for (std::ptrdiff_t row = top; row <= bottom; ++row)
            result.push_back(matrix[static_cast<std::size_t>(row)][static_cast<std::size_t>(right)]);
        --right;
        if (top <= bottom) {
            for (std::ptrdiff_t column = right; column >= left; --column)
                result.push_back(matrix[static_cast<std::size_t>(bottom)][static_cast<std::size_t>(column)]);
            --bottom;
        }
        if (left <= right) {
            for (std::ptrdiff_t row = bottom; row >= top; --row)
                result.push_back(matrix[static_cast<std::size_t>(row)][static_cast<std::size_t>(left)]);
            ++left;
        }
    }
    return result;
}

inline void demo(std::ostream& out) {
    const Ints values{4, 0, 7, 2, 0, 9};
    out << "sum: " << sum(values) << "\nsecond distinct max: "
        << *second_largest_distinct(values) << "\nzeroes moved:";
    for (int value : move_zeroes_to_end(values)) out << ' ' << value;
    out << '\n';
}

} // namespace sequences

// -----------------------------------------------------------------------------
// 05. Strings: traversal, parsing, normalization, and common interview tasks
// -----------------------------------------------------------------------------
namespace strings {

inline std::string lowercase(std::string text) {
    for (char& ch : text) ch = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
    return text;
}

inline std::string uppercase(std::string text) {
    for (char& ch : text) ch = static_cast<char>(std::toupper(static_cast<unsigned char>(ch)));
    return text;
}

inline std::string reverse(std::string text) {
    std::reverse(text.begin(), text.end());
    return text;
}

inline bool palindrome(std::string_view text) {
    std::size_t left = 0, right = text.size();
    while (left < right) {
        --right;
        if (text[left++] != text[right]) return false;
    }
    return true;
}

inline bool palindrome_alphanumeric(std::string_view text) {
    std::size_t left = 0, right = text.size();
    while (left < right) {
        while (left < right && !std::isalnum(static_cast<unsigned char>(text[left]))) ++left;
        while (left < right && !std::isalnum(static_cast<unsigned char>(text[right - 1]))) --right;
        if (left < right && std::tolower(static_cast<unsigned char>(text[left])) !=
                            std::tolower(static_cast<unsigned char>(text[right - 1]))) return false;
        ++left;
        --right;
    }
    return true;
}

inline std::map<char, std::size_t> character_frequency(std::string_view text) {
    std::map<char, std::size_t> counts;
    for (char ch : text) ++counts[ch];
    return counts;
}

inline std::optional<char> first_non_repeating(std::string_view text) {
    const auto counts = character_frequency(text);
    for (char ch : text) if (counts.at(ch) == 1) return ch;
    return std::nullopt;
}

inline bool are_anagrams(std::string_view left, std::string_view right) {
    if (left.size() != right.size()) return false;
    std::array<int, 256> counts{};
    for (unsigned char ch : left) ++counts[ch];
    for (unsigned char ch : right) if (--counts[ch] < 0) return false;
    return true;
}

inline std::string remove_spaces(std::string_view text) {
    std::string result;
    for (char ch : text) if (!std::isspace(static_cast<unsigned char>(ch))) result.push_back(ch);
    return result;
}

inline std::string trim(std::string_view text) {
    std::size_t first = 0, last = text.size();
    while (first < last && std::isspace(static_cast<unsigned char>(text[first]))) ++first;
    while (last > first && std::isspace(static_cast<unsigned char>(text[last - 1]))) --last;
    return std::string(text.substr(first, last - first));
}

inline std::string reverse_words(std::string_view text) {
    auto words = basics::split_words(text);
    std::reverse(words.begin(), words.end());
    std::ostringstream output;
    for (std::size_t i = 0; i < words.size(); ++i) {
        if (i != 0) output << ' ';
        output << words[i];
    }
    return output.str();
}

inline std::string run_length_encode(std::string_view text) {
    std::ostringstream result;
    for (std::size_t begin = 0; begin < text.size();) {
        std::size_t end = begin + 1;
        while (end < text.size() && text[end] == text[begin]) ++end;
        result << text[begin] << end - begin;
        begin = end;
    }
    return result.str();
}

inline std::string run_length_decode(std::string_view encoded) {
    std::string result;
    for (std::size_t i = 0; i < encoded.size();) {
        const char symbol = encoded[i++];
        if (i == encoded.size() || !std::isdigit(static_cast<unsigned char>(encoded[i])))
            throw std::invalid_argument("expected a run length after each symbol");
        std::size_t count = 0;
        while (i < encoded.size() && std::isdigit(static_cast<unsigned char>(encoded[i]))) {
            const unsigned digit = static_cast<unsigned>(encoded[i++] - '0');
            if (count > (std::numeric_limits<std::size_t>::max() - digit) / 10)
                throw std::overflow_error("run length overflow");
            count = count * 10 + digit;
        }
        if (count > result.max_size() - result.size()) throw std::length_error("decoded text too long");
        result.append(count, symbol);
    }
    return result;
}

inline std::size_t longest_unique_substring(std::string_view text) {
    std::array<std::size_t, 256> last_seen;
    last_seen.fill(std::string_view::npos);
    std::size_t start = 0, best = 0;
    for (std::size_t i = 0; i < text.size(); ++i) {
        const unsigned char ch = static_cast<unsigned char>(text[i]);
        if (last_seen[ch] != std::string_view::npos && last_seen[ch] >= start)
            start = last_seen[ch] + 1;
        last_seen[ch] = i;
        best = std::max(best, i - start + 1);
    }
    return best;
}

inline std::string longest_common_prefix(const std::vector<std::string>& words) {
    if (words.empty()) return {};
    std::size_t length = words.front().size();
    for (std::size_t i = 1; i < words.size(); ++i) {
        length = std::min(length, words[i].size());
        std::size_t j = 0;
        while (j < length && words.front()[j] == words[i][j]) ++j;
        length = j;
    }
    return words.front().substr(0, length);
}

inline std::vector<std::size_t> kmp_prefix_table(std::string_view pattern) {
    std::vector<std::size_t> prefix(pattern.size(), 0);
    for (std::size_t i = 1, matched = 0; i < pattern.size();) {
        if (pattern[i] == pattern[matched]) prefix[i++] = ++matched;
        else if (matched != 0) matched = prefix[matched - 1];
        else prefix[i++] = 0;
    }
    return prefix;
}

inline std::vector<std::size_t> find_all_kmp(std::string_view text, std::string_view pattern) {
    if (pattern.empty()) throw std::invalid_argument("empty search pattern");
    const auto prefix = kmp_prefix_table(pattern);
    std::vector<std::size_t> matches;
    for (std::size_t i = 0, j = 0; i < text.size();) {
        if (text[i] == pattern[j]) {
            ++i;
            if (++j == pattern.size()) {
                matches.push_back(i - j);
                j = prefix[j - 1];
            }
        } else if (j != 0) j = prefix[j - 1];
        else ++i;
    }
    return matches;
}

inline std::string caesar_cipher(std::string text, int shift) {
    shift = ((shift % 26) + 26) % 26;
    for (char& ch : text) {
        if (ch >= 'a' && ch <= 'z') ch = static_cast<char>('a' + (ch - 'a' + shift) % 26);
        else if (ch >= 'A' && ch <= 'Z') ch = static_cast<char>('A' + (ch - 'A' + shift) % 26);
    }
    return text;
}

inline std::string to_roman(unsigned value) {
    if (value == 0 || value > 3999) throw std::out_of_range("Roman numerals support 1..3999");
    const std::array<std::pair<unsigned, const char*>, 13> symbols{{
        {1000,"M"},{900,"CM"},{500,"D"},{400,"CD"},{100,"C"},{90,"XC"},
        {50,"L"},{40,"XL"},{10,"X"},{9,"IX"},{5,"V"},{4,"IV"},{1,"I"}}};
    std::string result;
    for (const auto& [amount, symbol] : symbols)
        while (value >= amount) { result += symbol; value -= amount; }
    return result;
}

inline void demo(std::ostream& out) {
    out << "letters in ‘A man, a plan, a canal: Panama’: "
        << palindrome_alphanumeric("A man, a plan, a canal: Panama") << '\n';
    out << "longest unique window in ‘abrkaabcdefghijjxxx’: "
        << longest_unique_substring("abrkaabcdefghijjxxx") << '\n';
    out << "KMP matches:";
    for (auto position : find_all_kmp("bananana", "ana")) out << ' ' << position;
    out << '\n';
}

} // namespace strings

// -----------------------------------------------------------------------------
// 06. Searching. The binary-search routines require sorted input.
// -----------------------------------------------------------------------------
namespace searching {

template <class T>
std::optional<std::size_t> linear_search(const std::vector<T>& values, const T& target) {
    for (std::size_t i = 0; i < values.size(); ++i)
        if (values[i] == target) return i;
    return std::nullopt;
}

template <class T>
std::optional<std::size_t> binary_search_iterative(const std::vector<T>& values, const T& target) {
    std::size_t low = 0, high = values.size();
    while (low < high) {
        const std::size_t middle = low + (high - low) / 2;
        if (values[middle] < target) low = middle + 1;
        else if (target < values[middle]) high = middle;
        else return middle;
    }
    return std::nullopt;
}

template <class T>
std::optional<std::size_t> binary_search_recursive_range(
    const std::vector<T>& values, const T& target, std::size_t low, std::size_t high) {
    if (low >= high) return std::nullopt;
    const std::size_t middle = low + (high - low) / 2;
    if (values[middle] == target) return middle;
    if (target < values[middle]) return binary_search_recursive_range(values, target, low, middle);
    return binary_search_recursive_range(values, target, middle + 1, high);
}

template <class T>
std::size_t lower_bound_index(const std::vector<T>& values, const T& target) {
    return static_cast<std::size_t>(std::lower_bound(values.begin(), values.end(), target) - values.begin());
}

template <class T>
std::size_t upper_bound_index(const std::vector<T>& values, const T& target) {
    return static_cast<std::size_t>(std::upper_bound(values.begin(), values.end(), target) - values.begin());
}

template <class T>
std::pair<std::size_t, std::size_t> equal_range_indices(const std::vector<T>& values, const T& target) {
    const auto range = std::equal_range(values.begin(), values.end(), target);
    return {static_cast<std::size_t>(range.first - values.begin()),
            static_cast<std::size_t>(range.second - values.begin())};
}

inline std::optional<std::size_t> first_true_index(std::size_t size,
                                                    const std::function<bool(std::size_t)>& predicate) {
    std::size_t low = 0, high = size;
    while (low < high) {
        const std::size_t middle = low + (high - low) / 2;
        if (predicate(middle)) high = middle;
        else low = middle + 1;
    }
    return low == size ? std::nullopt : std::optional<std::size_t>(low);
}

inline std::optional<std::size_t> search_rotated(const std::vector<int>& values, int target) {
    std::size_t low = 0, high = values.size();
    while (low < high) {
        const std::size_t middle = low + (high - low) / 2;
        if (values[middle] == target) return middle;
        if (values[low] <= values[middle]) {
            if (values[low] <= target && target < values[middle]) high = middle;
            else low = middle + 1;
        } else {
            if (values[middle] < target && target <= values[high - 1]) low = middle + 1;
            else high = middle;
        }
    }
    return std::nullopt;
}

inline std::optional<int> integer_square_root(int value) {
    if (value < 0) return std::nullopt;
    int low = 0, high = std::min(value, 46340) + 1;
    while (low + 1 < high) {
        const int middle = low + (high - low) / 2;
        if (middle <= value / std::max(middle, 1)) low = middle;
        else high = middle;
    }
    return low;
}

inline std::optional<int> peak_element_index(const std::vector<int>& values) {
    if (values.empty()) return std::nullopt;
    std::size_t low = 0, high = values.size() - 1;
    while (low < high) {
        const std::size_t middle = low + (high - low) / 2;
        if (values[middle] < values[middle + 1]) low = middle + 1;
        else high = middle;
    }
    return static_cast<int>(low);
}

inline void demo(std::ostream& out) {
    const std::vector<int> sorted{1, 3, 3, 3, 7, 9};
    const auto range = equal_range_indices(sorted, 3);
    out << "3 occupies sorted indices [" << range.first << ", " << range.second << ")\n";
    out << "sqrt floor(99) = " << *integer_square_root(99) << '\n';
}

} // namespace searching

// -----------------------------------------------------------------------------
// 07. Sorting. Implementations are included alongside standard-library usage.
// -----------------------------------------------------------------------------
namespace sorting {

inline void bubble_sort(std::vector<int>& values) {
    for (std::size_t end = values.size(); end > 1; --end) {
        bool changed = false;
        for (std::size_t i = 1; i < end; ++i) {
            if (values[i - 1] > values[i]) {
                std::swap(values[i - 1], values[i]);
                changed = true;
            }
        }
        if (!changed) break;
    }
}

inline void selection_sort(std::vector<int>& values) {
    for (std::size_t first = 0; first < values.size(); ++first) {
        auto smallest = first;
        for (std::size_t candidate = first + 1; candidate < values.size(); ++candidate)
            if (values[candidate] < values[smallest]) smallest = candidate;
        if (smallest != first) std::swap(values[first], values[smallest]);
    }
}

inline void insertion_sort(std::vector<int>& values) {
    for (std::size_t i = 1; i < values.size(); ++i) {
        const int item = values[i];
        std::size_t hole = i;
        while (hole > 0 && values[hole - 1] > item) {
            values[hole] = values[hole - 1];
            --hole;
        }
        values[hole] = item;
    }
}

inline void merge_sort_range(std::vector<int>& values, std::vector<int>& buffer,
                             std::size_t first, std::size_t last) {
    if (last - first < 2) return;
    const std::size_t middle = first + (last - first) / 2;
    merge_sort_range(values, buffer, first, middle);
    merge_sort_range(values, buffer, middle, last);
    std::merge(values.begin() + static_cast<std::ptrdiff_t>(first),
               values.begin() + static_cast<std::ptrdiff_t>(middle),
               values.begin() + static_cast<std::ptrdiff_t>(middle),
               values.begin() + static_cast<std::ptrdiff_t>(last),
               buffer.begin() + static_cast<std::ptrdiff_t>(first));
    std::copy(buffer.begin() + static_cast<std::ptrdiff_t>(first),
              buffer.begin() + static_cast<std::ptrdiff_t>(last),
              values.begin() + static_cast<std::ptrdiff_t>(first));
}

inline void merge_sort(std::vector<int>& values) {
    std::vector<int> buffer(values.size());
    merge_sort_range(values, buffer, 0, values.size());
}

inline std::size_t partition_lomuto(std::vector<int>& values, std::size_t low, std::size_t high) {
    const int pivot = values[high];
    std::size_t boundary = low;
    for (std::size_t i = low; i < high; ++i) {
        if (values[i] <= pivot) std::swap(values[boundary++], values[i]);
    }
    std::swap(values[boundary], values[high]);
    return boundary;
}

inline void quick_sort_range(std::vector<int>& values, std::size_t low, std::size_t high) {
    if (low >= high) return;
    const std::size_t pivot = partition_lomuto(values, low, high);
    if (pivot > low) quick_sort_range(values, low, pivot - 1);
    if (pivot < high) quick_sort_range(values, pivot + 1, high);
}

inline void quick_sort(std::vector<int>& values) {
    if (!values.empty()) quick_sort_range(values, 0, values.size() - 1);
}

inline void heap_sort(std::vector<int>& values) {
    std::make_heap(values.begin(), values.end());
    std::sort_heap(values.begin(), values.end());
}

inline std::vector<int> k_largest(std::vector<int> values, std::size_t count) {
    count = std::min(count, values.size());
    if (count == 0) return {};
    std::partial_sort(values.begin(), values.begin() + static_cast<std::ptrdiff_t>(count), values.end(),
                      std::greater<int>{});
    values.resize(count);
    return values;
}

inline std::vector<int> k_smallest(std::vector<int> values, std::size_t count) {
    count = std::min(count, values.size());
    if (count == 0) return {};
    std::partial_sort(values.begin(), values.begin() + static_cast<std::ptrdiff_t>(count), values.end());
    values.resize(count);
    return values;
}

inline std::vector<int> merge_k_sorted(const std::vector<std::vector<int>>& lists) {
    using Entry = std::tuple<int, std::size_t, std::size_t>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> pending;
    std::size_t total = 0;
    for (std::size_t list = 0; list < lists.size(); ++list) {
        total += lists[list].size();
        if (!lists[list].empty()) pending.emplace(lists[list][0], list, 0);
    }
    std::vector<int> result;
    result.reserve(total);
    while (!pending.empty()) {
        const auto [value, list, index] = pending.top();
        pending.pop();
        result.push_back(value);
        const std::size_t next = index + 1;
        if (next < lists[list].size()) pending.emplace(lists[list][next], list, next);
    }
    return result;
}

inline void counting_sort_nonnegative(std::vector<int>& values) {
    if (values.empty()) return;
    if (*std::min_element(values.begin(), values.end()) < 0)
        throw std::invalid_argument("counting sort expects nonnegative integers");
    const int maximum = *std::max_element(values.begin(), values.end());
    std::vector<std::size_t> count(static_cast<std::size_t>(maximum) + 1, 0);
    for (int value : values) ++count[static_cast<std::size_t>(value)];
    std::size_t output = 0;
    for (std::size_t value = 0; value < count.size(); ++value) {
        while (count[value] > 0) {
            values[output++] = static_cast<int>(value);
            --count[value];
        }
    }
}

inline void sort_colors_012(std::vector<int>& values) {
    std::size_t low = 0, current = 0, high = values.size();
    while (current < high) {
        if (values[current] == 0) std::swap(values[low++], values[current++]);
        else if (values[current] == 1) ++current;
        else if (values[current] == 2) std::swap(values[current], values[--high]);
        else throw std::invalid_argument("values must be 0, 1, or 2");
    }
}

inline std::vector<int> relative_sort(const std::vector<int>& values,
                                      const std::vector<int>& priority) {
    std::unordered_map<int, std::size_t> rank;
    for (std::size_t i = 0; i < priority.size(); ++i) rank.emplace(priority[i], i);
    std::vector<int> result = values;
    std::stable_sort(result.begin(), result.end(), [&](int a, int b) {
        const auto ra = rank.find(a), rb = rank.find(b);
        if (ra != rank.end() && rb != rank.end()) return ra->second < rb->second;
        if (ra != rank.end()) return true;
        if (rb != rank.end()) return false;
        return a < b;
    });
    return result;
}

inline void demo(std::ostream& out) {
    std::vector<int> values{8, 3, 1, 9, 4, 3};
    quick_sort(values);
    out << "quick sort:";
    for (int value : values) out << ' ' << value;
    out << '\n';
}

} // namespace sorting

// -----------------------------------------------------------------------------
// 08. Recursion and backtracking
// -----------------------------------------------------------------------------
namespace recursion {

inline long long sum_to_n(unsigned n) {
    return n == 0 ? 0 : static_cast<long long>(n) + sum_to_n(n - 1);
}

inline long long power_linear(long long base, unsigned exponent) {
    return exponent == 0 ? 1 : base * power_linear(base, exponent - 1);
}

inline long long power_fast(long long base, unsigned exponent) {
    if (exponent == 0) return 1;
    const long long half = power_fast(base, exponent / 2);
    return exponent % 2 == 0 ? half * half : half * half * base;
}

inline bool is_sorted_recursive(const std::vector<int>& values, std::size_t index = 1) {
    return index >= values.size() ||
           (values[index - 1] <= values[index] && is_sorted_recursive(values, index + 1));
}

inline int recursive_binary_search(const std::vector<int>& values, int target,
                                   int low, int high) {
    if (low > high) return -1;
    const int middle = low + (high - low) / 2;
    if (values[static_cast<std::size_t>(middle)] == target) return middle;
    if (target < values[static_cast<std::size_t>(middle)])
        return recursive_binary_search(values, target, low, middle - 1);
    return recursive_binary_search(values, target, middle + 1, high);
}

inline std::vector<std::string> subsequences(std::string_view text) {
    std::vector<std::string> result;
    std::string current;
    std::function<void(std::size_t)> build = [&](std::size_t index) {
        if (index == text.size()) {
            result.push_back(current);
            return;
        }
        build(index + 1);
        current.push_back(text[index]);
        build(index + 1);
        current.pop_back();
    };
    build(0);
    return result;
}

inline std::vector<std::vector<int>> subsets(const std::vector<int>& values) {
    std::vector<std::vector<int>> result;
    std::vector<int> current;
    std::function<void(std::size_t)> build = [&](std::size_t index) {
        if (index == values.size()) {
            result.push_back(current);
            return;
        }
        build(index + 1);
        current.push_back(values[index]);
        build(index + 1);
        current.pop_back();
    };
    build(0);
    return result;
}

inline std::vector<std::vector<int>> unique_subsets(std::vector<int> values) {
    std::sort(values.begin(), values.end());
    std::vector<std::vector<int>> result;
    std::vector<int> current;
    std::function<void(std::size_t)> build = [&](std::size_t start) {
        result.push_back(current);
        for (std::size_t i = start; i < values.size(); ++i) {
            if (i != start && values[i] == values[i - 1]) continue;
            current.push_back(values[i]);
            build(i + 1);
            current.pop_back();
        }
    };
    build(0);
    return result;
}

inline std::vector<std::vector<int>> permutations(std::vector<int> values) {
    std::vector<std::vector<int>> result;
    std::sort(values.begin(), values.end());
    do result.push_back(values); while (std::next_permutation(values.begin(), values.end()));
    return result;
}

inline std::vector<std::vector<int>> combinations(int n, int k) {
    if (n < 0 || k < 0) throw std::invalid_argument("n and k must be nonnegative");
    std::vector<std::vector<int>> result;
    std::vector<int> current;
    std::function<void(int)> build = [&](int next) {
        if (static_cast<int>(current.size()) == k) {
            result.push_back(current);
            return;
        }
        const int need = k - static_cast<int>(current.size());
        for (int value = next; value <= n - need + 1; ++value) {
            current.push_back(value);
            build(value + 1);
            current.pop_back();
        }
    };
    if (k <= n) build(1);
    return result;
}

inline std::vector<std::string> balanced_parentheses(unsigned pairs) {
    std::vector<std::string> result;
    std::string current;
    std::function<void(unsigned, unsigned)> build = [&](unsigned open, unsigned close) {
        if (current.size() == pairs * 2) {
            result.push_back(current);
            return;
        }
        if (open < pairs) {
            current.push_back('(');
            build(open + 1, close);
            current.pop_back();
        }
        if (close < open) {
            current.push_back(')');
            build(open, close + 1);
            current.pop_back();
        }
    };
    build(0, 0);
    return result;
}

inline std::vector<std::string> maze_paths(const std::vector<std::vector<int>>& maze) {
    if (maze.empty() || maze.front().empty()) return {};
    const std::size_t rows = maze.size(), columns = maze.front().size();
    for (const auto& row : maze)
        if (row.size() != columns) throw std::invalid_argument("maze must be rectangular");
    std::vector<std::string> paths;
    std::string path;
    std::vector<std::vector<bool>> visited(rows, std::vector<bool>(columns, false));
    const std::array<int, 4> dr{1, 0, 0, -1};
    const std::array<int, 4> dc{0, -1, 1, 0};
    const std::array<char, 4> move{'D', 'L', 'R', 'U'};
    std::function<void(int, int)> explore = [&](int row, int column) {
        if (row == static_cast<int>(rows - 1) && column == static_cast<int>(columns - 1)) {
            paths.push_back(path);
            return;
        }
        visited[static_cast<std::size_t>(row)][static_cast<std::size_t>(column)] = true;
        for (std::size_t direction = 0; direction < move.size(); ++direction) {
            const int nr = row + dr[direction], nc = column + dc[direction];
            if (nr < 0 || nc < 0 || nr >= static_cast<int>(rows) || nc >= static_cast<int>(columns)) continue;
            if (maze[static_cast<std::size_t>(nr)][static_cast<std::size_t>(nc)] == 0 ||
                visited[static_cast<std::size_t>(nr)][static_cast<std::size_t>(nc)]) continue;
            path.push_back(move[direction]);
            explore(nr, nc);
            path.pop_back();
        }
        visited[static_cast<std::size_t>(row)][static_cast<std::size_t>(column)] = false;
    };
    if (maze[0][0] != 0 && maze[rows - 1][columns - 1] != 0) explore(0, 0);
    return paths;
}

inline std::vector<std::vector<std::string>> n_queens(unsigned n) {
    std::vector<std::vector<std::string>> answers;
    std::vector<std::string> board(n, std::string(n, '.'));
    std::vector<bool> column(n, false), diagonal_down(n * 2, false), diagonal_up(n * 2, false);
    std::function<void(unsigned)> place = [&](unsigned row) {
        if (row == n) {
            answers.push_back(board);
            return;
        }
        for (unsigned col = 0; col < n; ++col) {
            const std::size_t down = row + col, up = row + n - 1 - col;
            if (column[col] || diagonal_down[down] || diagonal_up[up]) continue;
            column[col] = diagonal_down[down] = diagonal_up[up] = true;
            board[row][col] = 'Q';
            place(row + 1);
            board[row][col] = '.';
            column[col] = diagonal_down[down] = diagonal_up[up] = false;
        }
    };
    place(0);
    return answers;
}

inline void demo(std::ostream& out) {
    out << "balanced parenthesis strings for 3 pairs:\n";
    for (const auto& value : balanced_parentheses(3)) out << value << '\n';
    out << "four queens solutions: " << n_queens(4).size() << '\n';
}

} // namespace recursion

// -----------------------------------------------------------------------------
// 09. Linked list implementations with ownership and pointer invariants
// -----------------------------------------------------------------------------
namespace linked_lists {

class SinglyLinkedList {
    struct Node {
        int value;
        std::unique_ptr<Node> next;
        explicit Node(int item) : value(item) {}
    };

    std::unique_ptr<Node> head_;
    Node* tail_ = nullptr;
    std::size_t size_ = 0;

public:
    SinglyLinkedList() = default;
    SinglyLinkedList(const SinglyLinkedList&) = delete;
    SinglyLinkedList& operator=(const SinglyLinkedList&) = delete;
    SinglyLinkedList(SinglyLinkedList&&) noexcept = default;
    SinglyLinkedList& operator=(SinglyLinkedList&&) noexcept = default;

    bool empty() const noexcept { return size_ == 0; }
    std::size_t size() const noexcept { return size_; }

    void push_front(int value) {
        auto node = std::make_unique<Node>(value);
        node->next = std::move(head_);
        if (!node->next) tail_ = node.get();
        head_ = std::move(node);
        ++size_;
    }

    void push_back(int value) {
        auto node = std::make_unique<Node>(value);
        Node* raw = node.get();
        if (tail_) tail_->next = std::move(node);
        else head_ = std::move(node);
        tail_ = raw;
        ++size_;
    }

    std::optional<int> pop_front() {
        if (!head_) return std::nullopt;
        const int value = head_->value;
        head_ = std::move(head_->next);
        --size_;
        if (!head_) tail_ = nullptr;
        return value;
    }

    bool erase_first(int value) {
        std::unique_ptr<Node>* link = &head_;
        while (*link && (*link)->value != value) link = &((*link)->next);
        if (!*link) return false;
        const bool deleting_tail = link->get() == tail_;
        *link = std::move((*link)->next);
        --size_;
        if (deleting_tail) {
            tail_ = nullptr;
            for (Node* node = head_.get(); node; node = node->next.get()) tail_ = node;
        }
        return true;
    }

    bool contains(int value) const noexcept {
        for (Node* node = head_.get(); node; node = node->next.get())
            if (node->value == value) return true;
        return false;
    }

    std::vector<int> values() const {
        std::vector<int> result;
        result.reserve(size_);
        for (Node* node = head_.get(); node; node = node->next.get()) result.push_back(node->value);
        return result;
    }

    void reverse() noexcept {
        Node* previous = nullptr;
        Node* current = head_.get();
        tail_ = current;
        while (current) {
            Node* next = current->next.get();
            current->next.release();
            current->next.reset(previous);
            previous = current;
            current = next;
        }
        head_.release();
        head_.reset(previous);
    }

    std::optional<int> middle() const noexcept {
        Node* slow = head_.get();
        Node* fast = head_.get();
        while (fast && fast->next) {
            slow = slow->next.get();
            fast = fast->next->next.get();
        }
        if (!slow) return std::nullopt;
        return slow->value;
    }
};

class DoublyLinkedList {
    struct Node {
        int value;
        Node* previous = nullptr;
        std::unique_ptr<Node> next;
        explicit Node(int item) : value(item) {}
    };

    std::unique_ptr<Node> head_;
    Node* tail_ = nullptr;
    std::size_t size_ = 0;

public:
    std::size_t size() const noexcept { return size_; }

    void push_front(int value) {
        auto node = std::make_unique<Node>(value);
        node->next = std::move(head_);
        if (node->next) node->next->previous = node.get();
        else tail_ = node.get();
        head_ = std::move(node);
        ++size_;
    }

    void push_back(int value) {
        auto node = std::make_unique<Node>(value);
        node->previous = tail_;
        Node* raw = node.get();
        if (tail_) tail_->next = std::move(node);
        else head_ = std::move(node);
        tail_ = raw;
        ++size_;
    }

    bool erase_first(int value) {
        Node* current = head_.get();
        while (current && current->value != value) current = current->next.get();
        if (!current) return false;
        if (current->previous) {
            auto removed = std::move(current->previous->next);
            current->previous->next = std::move(removed->next);
            if (current->previous->next) current->previous->next->previous = current->previous;
            else tail_ = current->previous;
        } else {
            head_ = std::move(head_->next);
            if (head_) head_->previous = nullptr;
            else tail_ = nullptr;
        }
        --size_;
        return true;
    }

    std::vector<int> forward() const {
        std::vector<int> result;
        for (Node* node = head_.get(); node; node = node->next.get()) result.push_back(node->value);
        return result;
    }

    std::vector<int> backward() const {
        std::vector<int> result;
        for (Node* node = tail_; node; node = node->previous) result.push_back(node->value);
        return result;
    }
};

inline void demo(std::ostream& out) {
    SinglyLinkedList list;
    for (int value : {10, 20, 30, 40}) list.push_back(value);
    list.reverse();
    out << "reversed list:";
    for (int value : list.values()) out << ' ' << value;
    out << " middle=" << *list.middle() << '\n';
}

} // namespace linked_lists

// -----------------------------------------------------------------------------
// 10. Stack, queue, deque, and monotonic-stack applications
// -----------------------------------------------------------------------------
namespace linear_structures {

template <class T>
class MinStack {
    std::vector<std::pair<T, T>> entries_;
public:
    bool empty() const noexcept { return entries_.empty(); }
    std::size_t size() const noexcept { return entries_.size(); }
    void push(const T& value) {
        const T minimum = entries_.empty() ? value : std::min(value, entries_.back().second);
        entries_.emplace_back(value, minimum);
    }
    std::optional<T> top() const {
        if (empty()) return std::nullopt;
        return entries_.back().first;
    }
    std::optional<T> minimum() const {
        if (empty()) return std::nullopt;
        return entries_.back().second;
    }
    std::optional<T> pop() {
        if (empty()) return std::nullopt;
        T value = entries_.back().first;
        entries_.pop_back();
        return value;
    }
};

template <class T>
class TwoStackQueue {
    std::stack<T> incoming_, outgoing_;
    void transfer() {
        if (!outgoing_.empty()) return;
        while (!incoming_.empty()) {
            outgoing_.push(std::move(incoming_.top()));
            incoming_.pop();
        }
    }
public:
    bool empty() const noexcept { return incoming_.empty() && outgoing_.empty(); }
    std::size_t size() const noexcept { return incoming_.size() + outgoing_.size(); }
    void push(T value) { incoming_.push(std::move(value)); }
    std::optional<T> front() {
        transfer();
        if (outgoing_.empty()) return std::nullopt;
        return outgoing_.top();
    }
    std::optional<T> pop() {
        transfer();
        if (outgoing_.empty()) return std::nullopt;
        T value = std::move(outgoing_.top());
        outgoing_.pop();
        return value;
    }
};

template <class T>
class CircularQueue {
    std::vector<std::optional<T>> slots_;
    std::size_t head_ = 0;
    std::size_t count_ = 0;
public:
    explicit CircularQueue(std::size_t capacity) : slots_(capacity) {
        if (capacity == 0) throw std::invalid_argument("capacity must be positive");
    }
    std::size_t size() const noexcept { return count_; }
    std::size_t capacity() const noexcept { return slots_.size(); }
    bool empty() const noexcept { return count_ == 0; }
    bool full() const noexcept { return count_ == slots_.size(); }
    bool push(T value) {
        if (full()) return false;
        slots_[(head_ + count_) % slots_.size()] = std::move(value);
        ++count_;
        return true;
    }
    std::optional<T> front() const {
        if (empty()) return std::nullopt;
        return slots_[head_];
    }
    std::optional<T> pop() {
        if (empty()) return std::nullopt;
        T value = std::move(*slots_[head_]);
        slots_[head_].reset();
        head_ = (head_ + 1) % slots_.size();
        --count_;
        return value;
    }
};

inline bool balanced_brackets(std::string_view expression) {
    std::vector<char> expected;
    for (char ch : expression) {
        if (ch == '(') expected.push_back(')');
        else if (ch == '[') expected.push_back(']');
        else if (ch == '{') expected.push_back('}');
        else if (ch == ')' || ch == ']' || ch == '}') {
            if (expected.empty() || expected.back() != ch) return false;
            expected.pop_back();
        }
    }
    return expected.empty();
}

inline std::vector<int> next_greater_elements(const std::vector<int>& values) {
    std::vector<int> result(values.size(), -1);
    std::vector<std::size_t> waiting;
    for (std::size_t i = 0; i < values.size(); ++i) {
        while (!waiting.empty() && values[waiting.back()] < values[i]) {
            result[waiting.back()] = values[i];
            waiting.pop_back();
        }
        waiting.push_back(i);
    }
    return result;
}

inline std::vector<int> sliding_window_maximum(const std::vector<int>& values, std::size_t width) {
    if (width == 0) throw std::invalid_argument("window width must be positive");
    if (width > values.size()) return {};
    std::deque<std::size_t> candidates;
    std::vector<int> result;
    for (std::size_t i = 0; i < values.size(); ++i) {
        while (!candidates.empty() && candidates.front() + width <= i) candidates.pop_front();
        while (!candidates.empty() && values[candidates.back()] <= values[i]) candidates.pop_back();
        candidates.push_back(i);
        if (i + 1 >= width) result.push_back(values[candidates.front()]);
    }
    return result;
}

inline std::optional<long long> evaluate_postfix(std::string_view expression) {
    std::istringstream input{std::string(expression)};
    std::stack<long long> values;
    for (std::string token; input >> token;) {
        if (token == "+" || token == "-" || token == "*" || token == "/") {
            if (values.size() < 2) return std::nullopt;
            const long long right = values.top(); values.pop();
            const long long left = values.top(); values.pop();
            if (token == "+") values.push(left + right);
            else if (token == "-") values.push(left - right);
            else if (token == "*") values.push(left * right);
            else {
                if (right == 0) return std::nullopt;
                values.push(left / right);
            }
        } else {
            const auto number = basics::parse_int(token);
            if (!number) return std::nullopt;
            values.push(*number);
        }
    }
    if (values.size() != 1) return std::nullopt;
    return values.top();
}

inline void demo(std::ostream& out) {
    MinStack<int> values;
    for (int value : {5, 2, 8, 1, 7}) values.push(value);
    out << "minimum on stack: " << *values.minimum() << '\n';
    out << "maxima for width 3:";
    for (int value : sliding_window_maximum({1, 3, -1, -3, 5, 3, 6, 7}, 3)) out << ' ' << value;
    out << '\n';
}

} // namespace linear_structures

// -----------------------------------------------------------------------------
// 11. Binary trees and binary search trees
// -----------------------------------------------------------------------------
namespace trees {

struct Node {
    int value;
    std::unique_ptr<Node> left;
    std::unique_ptr<Node> right;
    explicit Node(int item) : value(item) {}
};

inline std::unique_ptr<Node> insert_bst(std::unique_ptr<Node> root, int value) {
    if (!root) return std::make_unique<Node>(value);
    if (value < root->value) root->left = insert_bst(std::move(root->left), value);
    else if (value > root->value) root->right = insert_bst(std::move(root->right), value);
    return root;
}

inline bool contains_bst(const Node* root, int value) noexcept {
    while (root) {
        if (value == root->value) return true;
        root = value < root->value ? root->left.get() : root->right.get();
    }
    return false;
}

inline const Node* minimum_node(const Node* root) noexcept {
    while (root && root->left) root = root->left.get();
    return root;
}

inline std::unique_ptr<Node> erase_bst(std::unique_ptr<Node> root, int value) {
    if (!root) return nullptr;
    if (value < root->value) root->left = erase_bst(std::move(root->left), value);
    else if (value > root->value) root->right = erase_bst(std::move(root->right), value);
    else {
        if (!root->left) return std::move(root->right);
        if (!root->right) return std::move(root->left);
        const Node* successor = minimum_node(root->right.get());
        root->value = successor->value;
        root->right = erase_bst(std::move(root->right), successor->value);
    }
    return root;
}

inline int height(const Node* root) noexcept {
    if (!root) return 0;
    return 1 + std::max(height(root->left.get()), height(root->right.get()));
}

inline std::size_t count_nodes(const Node* root) noexcept {
    return root ? 1 + count_nodes(root->left.get()) + count_nodes(root->right.get()) : 0;
}

inline long long sum_nodes(const Node* root) noexcept {
    return root ? root->value + sum_nodes(root->left.get()) + sum_nodes(root->right.get()) : 0;
}

inline void preorder(const Node* root, std::vector<int>& output) {
    if (!root) return;
    output.push_back(root->value);
    preorder(root->left.get(), output);
    preorder(root->right.get(), output);
}

inline void inorder(const Node* root, std::vector<int>& output) {
    if (!root) return;
    inorder(root->left.get(), output);
    output.push_back(root->value);
    inorder(root->right.get(), output);
}

inline void postorder(const Node* root, std::vector<int>& output) {
    if (!root) return;
    postorder(root->left.get(), output);
    postorder(root->right.get(), output);
    output.push_back(root->value);
}

inline std::vector<std::vector<int>> level_order(const Node* root) {
    if (!root) return {};
    std::vector<std::vector<int>> levels;
    std::queue<const Node*> pending;
    pending.push(root);
    while (!pending.empty()) {
        const std::size_t width = pending.size();
        auto& level = levels.emplace_back();
        level.reserve(width);
        for (std::size_t i = 0; i < width; ++i) {
            const Node* node = pending.front(); pending.pop();
            level.push_back(node->value);
            if (node->left) pending.push(node->left.get());
            if (node->right) pending.push(node->right.get());
        }
    }
    return levels;
}

inline bool is_bst_range(const Node* root, long long low, long long high) noexcept {
    if (!root) return true;
    if (root->value <= low || root->value >= high) return false;
    return is_bst_range(root->left.get(), low, root->value) &&
           is_bst_range(root->right.get(), root->value, high);
}

inline bool is_bst(const Node* root) noexcept {
    return is_bst_range(root, std::numeric_limits<long long>::min(),
                        std::numeric_limits<long long>::max());
}

inline const Node* lowest_common_ancestor_bst(const Node* root, int a, int b) noexcept {
    while (root) {
        if (a < root->value && b < root->value) root = root->left.get();
        else if (a > root->value && b > root->value) root = root->right.get();
        else return root;
    }
    return nullptr;
}

inline std::vector<int> iterative_inorder(const Node* root) {
    std::vector<int> result;
    std::stack<const Node*> pending;
    const Node* current = root;
    while (current || !pending.empty()) {
        while (current) { pending.push(current); current = current->left.get(); }
        current = pending.top(); pending.pop();
        result.push_back(current->value);
        current = current->right.get();
    }
    return result;
}

inline std::vector<int> zigzag_level_order(const Node* root) {
    auto levels = level_order(root);
    for (std::size_t i = 1; i < levels.size(); i += 2)
        std::reverse(levels[i].begin(), levels[i].end());
    std::vector<int> result;
    for (const auto& level : levels) result.insert(result.end(), level.begin(), level.end());
    return result;
}

inline void demo(std::ostream& out) {
    std::unique_ptr<Node> root;
    for (int value : {8, 3, 10, 1, 6, 14, 4, 7, 13}) root = insert_bst(std::move(root), value);
    out << "BST inorder:";
    for (int value : iterative_inorder(root.get())) out << ' ' << value;
    out << "\nheight=" << height(root.get()) << " nodes=" << count_nodes(root.get()) << '\n';
}

} // namespace trees

// -----------------------------------------------------------------------------
// 12. Graph traversal, shortest paths, disjoint sets, and spanning trees
// -----------------------------------------------------------------------------
namespace graphs {

using AdjacencyList = std::vector<std::vector<int>>;

inline std::vector<int> breadth_first(const AdjacencyList& graph, int start) {
    if (start < 0 || static_cast<std::size_t>(start) >= graph.size())
        throw std::out_of_range("start vertex outside graph");
    std::vector<int> order;
    std::vector<bool> visited(graph.size(), false);
    std::queue<int> pending;
    pending.push(start);
    visited[static_cast<std::size_t>(start)] = true;
    while (!pending.empty()) {
        const int vertex = pending.front(); pending.pop();
        order.push_back(vertex);
        for (int neighbor : graph[static_cast<std::size_t>(vertex)]) {
            if (neighbor < 0 || static_cast<std::size_t>(neighbor) >= graph.size())
                throw std::out_of_range("neighbor outside graph");
            if (!visited[static_cast<std::size_t>(neighbor)]) {
                visited[static_cast<std::size_t>(neighbor)] = true;
                pending.push(neighbor);
            }
        }
    }
    return order;
}

inline std::vector<int> depth_first(const AdjacencyList& graph, int start) {
    if (start < 0 || static_cast<std::size_t>(start) >= graph.size())
        throw std::out_of_range("start vertex outside graph");
    std::vector<int> order;
    std::vector<bool> visited(graph.size(), false);
    std::function<void(int)> visit = [&](int vertex) {
        visited[static_cast<std::size_t>(vertex)] = true;
        order.push_back(vertex);
        for (int neighbor : graph[static_cast<std::size_t>(vertex)]) {
            if (neighbor < 0 || static_cast<std::size_t>(neighbor) >= graph.size())
                throw std::out_of_range("neighbor outside graph");
            if (!visited[static_cast<std::size_t>(neighbor)]) visit(neighbor);
        }
    };
    visit(start);
    return order;
}

inline std::vector<int> topological_sort(const AdjacencyList& graph) {
    std::vector<std::size_t> indegree(graph.size(), 0);
    for (const auto& neighbors : graph)
        for (int neighbor : neighbors) {
            if (neighbor < 0 || static_cast<std::size_t>(neighbor) >= graph.size())
                throw std::out_of_range("neighbor outside graph");
            ++indegree[static_cast<std::size_t>(neighbor)];
        }
    std::queue<int> ready;
    for (std::size_t vertex = 0; vertex < graph.size(); ++vertex)
        if (indegree[vertex] == 0) ready.push(static_cast<int>(vertex));
    std::vector<int> order;
    while (!ready.empty()) {
        const int vertex = ready.front(); ready.pop();
        order.push_back(vertex);
        for (int neighbor : graph[static_cast<std::size_t>(vertex)])
            if (--indegree[static_cast<std::size_t>(neighbor)] == 0) ready.push(neighbor);
    }
    if (order.size() != graph.size()) throw std::invalid_argument("directed graph contains a cycle");
    return order;
}

class DisjointSet {
    std::vector<int> parent_;
    std::vector<unsigned> rank_;
    std::size_t components_;
public:
    explicit DisjointSet(std::size_t size) : parent_(size), rank_(size, 0), components_(size) {
        std::iota(parent_.begin(), parent_.end(), 0);
    }
    int find(int vertex) {
        if (vertex < 0 || static_cast<std::size_t>(vertex) >= parent_.size())
            throw std::out_of_range("vertex outside disjoint set");
        int& parent = parent_[static_cast<std::size_t>(vertex)];
        if (parent != vertex) parent = find(parent);
        return parent;
    }
    bool unite(int left, int right) {
        left = find(left); right = find(right);
        if (left == right) return false;
        if (rank_[static_cast<std::size_t>(left)] < rank_[static_cast<std::size_t>(right)])
            std::swap(left, right);
        parent_[static_cast<std::size_t>(right)] = left;
        if (rank_[static_cast<std::size_t>(left)] == rank_[static_cast<std::size_t>(right)])
            ++rank_[static_cast<std::size_t>(left)];
        --components_;
        return true;
    }
    std::size_t components() const noexcept { return components_; }
};

struct WeightedEdge { int from; int to; int weight; };

inline long long kruskal_mst(std::size_t vertices, std::vector<WeightedEdge> edges) {
    std::sort(edges.begin(), edges.end(), [](const auto& a, const auto& b) { return a.weight < b.weight; });
    DisjointSet sets(vertices);
    long long total = 0;
    std::size_t used = 0;
    for (const auto& edge : edges) {
        if (edge.from < 0 || edge.to < 0 || static_cast<std::size_t>(edge.from) >= vertices ||
            static_cast<std::size_t>(edge.to) >= vertices)
            throw std::out_of_range("edge endpoint outside graph");
        if (sets.unite(edge.from, edge.to)) {
            total += edge.weight;
            ++used;
        }
    }
    if (vertices > 0 && used + 1 != vertices) throw std::invalid_argument("graph is disconnected");
    return total;
}

using WeightedGraph = std::vector<std::vector<std::pair<int, int>>>;

inline std::vector<long long> dijkstra(const WeightedGraph& graph, int source) {
    if (source < 0 || static_cast<std::size_t>(source) >= graph.size())
        throw std::out_of_range("source outside graph");
    constexpr long long infinity = std::numeric_limits<long long>::max();
    std::vector<long long> distance(graph.size(), infinity);
    using Entry = std::pair<long long, int>;
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> pending;
    distance[static_cast<std::size_t>(source)] = 0;
    pending.emplace(0, source);
    while (!pending.empty()) {
        const auto [cost, vertex] = pending.top(); pending.pop();
        if (cost != distance[static_cast<std::size_t>(vertex)]) continue;
        for (const auto& [neighbor, weight] : graph[static_cast<std::size_t>(vertex)]) {
            if (weight < 0) throw std::invalid_argument("Dijkstra requires nonnegative weights");
            if (neighbor < 0 || static_cast<std::size_t>(neighbor) >= graph.size())
                throw std::out_of_range("neighbor outside graph");
            if (cost <= infinity - weight && cost + weight < distance[static_cast<std::size_t>(neighbor)]) {
                distance[static_cast<std::size_t>(neighbor)] = cost + weight;
                pending.emplace(cost + weight, neighbor);
            }
        }
    }
    return distance;
}

inline std::vector<std::vector<long long>> floyd_warshall(
    std::vector<std::vector<long long>> distance, long long infinity) {
    const std::size_t count = distance.size();
    for (const auto& row : distance)
        if (row.size() != count) throw std::invalid_argument("distance matrix must be square");
    for (std::size_t middle = 0; middle < count; ++middle)
        for (std::size_t from = 0; from < count; ++from)
            for (std::size_t to = 0; to < count; ++to)
                if (distance[from][middle] != infinity && distance[middle][to] != infinity &&
                    distance[from][middle] + distance[middle][to] < distance[from][to])
                    distance[from][to] = distance[from][middle] + distance[middle][to];
    return distance;
}

inline void demo(std::ostream& out) {
    const AdjacencyList graph{{1, 2}, {0, 3}, {0, 3}, {1, 2}};
    out << "BFS:";
    for (int vertex : breadth_first(graph, 0)) out << ' ' << vertex;
    out << "\nMST weight: " << kruskal_mst(4, {{0, 1, 2}, {0, 2, 5}, {1, 2, 1}, {2, 3, 3}}) << '\n';
}

} // namespace graphs

// -----------------------------------------------------------------------------
// 13. Hash tables, tries, and disjoint-set based grouping
// -----------------------------------------------------------------------------
namespace associative_structures {

class Trie {
    struct Node {
        std::array<std::unique_ptr<Node>, 26> children{};
        bool terminal = false;
    };
    Node root_;
    static std::size_t index(char ch) {
        if (ch < 'a' || ch > 'z') throw std::invalid_argument("trie accepts lowercase a-z");
        return static_cast<std::size_t>(ch - 'a');
    }
public:
    void insert(std::string_view word) {
        Node* node = &root_;
        for (char ch : word) {
            auto& next = node->children[index(ch)];
            if (!next) next = std::make_unique<Node>();
            node = next.get();
        }
        node->terminal = true;
    }
    bool contains(std::string_view word) const {
        const Node* node = &root_;
        for (char ch : word) {
            const auto& next = node->children[index(ch)];
            if (!next) return false;
            node = next.get();
        }
        return node->terminal;
    }
    bool has_prefix(std::string_view prefix) const {
        const Node* node = &root_;
        for (char ch : prefix) {
            const auto& next = node->children[index(ch)];
            if (!next) return false;
            node = next.get();
        }
        return true;
    }
};

inline std::vector<std::vector<std::string>> group_anagrams(const std::vector<std::string>& words) {
    std::map<std::array<int, 26>, std::vector<std::string>> groups;
    for (const auto& word : words) {
        std::array<int, 26> signature{};
        for (char ch : word) {
            const char lower = static_cast<char>(std::tolower(static_cast<unsigned char>(ch)));
            if (lower < 'a' || lower > 'z') throw std::invalid_argument("ASCII letters only");
            ++signature[static_cast<std::size_t>(lower - 'a')];
        }
        groups[signature].push_back(word);
    }
    std::vector<std::vector<std::string>> result;
    for (auto& [signature, group] : groups) {
        (void)signature;
        result.push_back(std::move(group));
    }
    return result;
}

inline std::vector<int> top_k_frequent(const std::vector<int>& values, std::size_t k) {
    std::unordered_map<int, std::size_t> count;
    for (int value : values) ++count[value];
    std::vector<std::pair<int, std::size_t>> entries(count.begin(), count.end());
    std::partial_sort(entries.begin(), entries.begin() + static_cast<std::ptrdiff_t>(std::min(k, entries.size())),
                      entries.end(), [](const auto& a, const auto& b) {
                          return a.second != b.second ? a.second > b.second : a.first < b.first;
                      });
    const std::size_t amount = std::min(k, entries.size());
    std::vector<int> result;
    for (std::size_t i = 0; i < amount; ++i) result.push_back(entries[i].first);
    return result;
}

inline void demo(std::ostream& out) {
    Trie words;
    for (auto word : {"car", "card", "care", "cat"}) words.insert(word);
    out << "trie contains card: " << words.contains("card")
        << "; prefix ca: " << words.has_prefix("ca") << '\n';
}

} // namespace associative_structures

// -----------------------------------------------------------------------------
// 13b. Ordered maps, caches, heaps, and practical STL patterns
// -----------------------------------------------------------------------------
namespace stl_practice {

template <class Key, class Value>
class LruCache {
    using Entry = std::pair<Key, Value>;
    std::size_t capacity_;
    std::list<Entry> recent_first_;
    std::unordered_map<Key, typename std::list<Entry>::iterator> positions_;
public:
    explicit LruCache(std::size_t capacity) : capacity_(capacity) {
        if (capacity == 0) throw std::invalid_argument("cache capacity must be positive");
    }
    std::size_t size() const noexcept { return positions_.size(); }
    bool contains(const Key& key) const { return positions_.find(key) != positions_.end(); }
    std::optional<Value> get(const Key& key) {
        const auto found = positions_.find(key);
        if (found == positions_.end()) return std::nullopt;
        recent_first_.splice(recent_first_.begin(), recent_first_, found->second);
        return found->second->second;
    }
    void put(Key key, Value value) {
        const auto found = positions_.find(key);
        if (found != positions_.end()) {
            found->second->second = std::move(value);
            recent_first_.splice(recent_first_.begin(), recent_first_, found->second);
            return;
        }
        recent_first_.emplace_front(std::move(key), std::move(value));
        positions_[recent_first_.front().first] = recent_first_.begin();
        if (positions_.size() > capacity_) {
            positions_.erase(recent_first_.back().first);
            recent_first_.pop_back();
        }
    }
    bool erase(const Key& key) {
        const auto found = positions_.find(key);
        if (found == positions_.end()) return false;
        recent_first_.erase(found->second);
        positions_.erase(found);
        return true;
    }
    std::vector<Entry> most_recent_first() const {
        return {recent_first_.begin(), recent_first_.end()};
    }
};

template <class T, class Compare = std::less<T>>
class BinaryHeap {
    std::vector<T> values_;
    Compare compare_;
    std::size_t parent(std::size_t child) const noexcept { return (child - 1) / 2; }
    std::size_t left(std::size_t root) const noexcept { return root * 2 + 1; }
    std::size_t right(std::size_t root) const noexcept { return root * 2 + 2; }
    void sift_up(std::size_t child) {
        while (child > 0) {
            const std::size_t p = parent(child);
            if (!compare_(values_[child], values_[p])) break;
            std::swap(values_[child], values_[p]);
            child = p;
        }
    }
    void sift_down(std::size_t root) {
        while (left(root) < values_.size()) {
            std::size_t preferred = left(root);
            if (right(root) < values_.size() && compare_(values_[right(root)], values_[preferred]))
                preferred = right(root);
            if (!compare_(values_[preferred], values_[root])) return;
            std::swap(values_[preferred], values_[root]);
            root = preferred;
        }
    }
public:
    BinaryHeap() = default;
    explicit BinaryHeap(std::vector<T> values) : values_(std::move(values)) {
        if (values_.size() > 1)
            for (std::size_t root = values_.size() / 2; root-- > 0;) sift_down(root);
    }
    bool empty() const noexcept { return values_.empty(); }
    std::size_t size() const noexcept { return values_.size(); }
    const T& top() const {
        if (empty()) throw std::out_of_range("top of empty heap");
        return values_.front();
    }
    void push(T value) {
        values_.push_back(std::move(value));
        sift_up(values_.size() - 1);
    }
    std::optional<T> pop() {
        if (empty()) return std::nullopt;
        T result = std::move(values_.front());
        if (values_.size() == 1) values_.pop_back();
        else {
            values_.front() = std::move(values_.back());
            values_.pop_back();
            sift_down(0);
        }
        return result;
    }
};

inline std::vector<std::pair<int, int>> sorted_frequency_pairs(const std::vector<int>& values) {
    std::unordered_map<int, int> count;
    for (int value : values) ++count[value];
    std::vector<std::pair<int, int>> result(count.begin(), count.end());
    std::sort(result.begin(), result.end(), [](const auto& left, const auto& right) {
        return left.second != right.second ? left.second > right.second : left.first < right.first;
    });
    return result;
}

inline std::vector<std::pair<int, int>> pair_sum_sorted(const std::vector<int>& values, int target) {
    std::vector<int> ordered = values;
    std::sort(ordered.begin(), ordered.end());
    std::vector<std::pair<int, int>> result;
    std::size_t left = 0, right = ordered.size();
    while (left < right && right > 0) {
        const long long sum = static_cast<long long>(ordered[left]) + ordered[right - 1];
        if (sum == target) {
            result.emplace_back(ordered[left], ordered[right - 1]);
            const int first = ordered[left], second = ordered[right - 1];
            while (left < right && ordered[left] == first) ++left;
            while (left < right && ordered[right - 1] == second) --right;
        } else if (sum < target) ++left;
        else --right;
    }
    return result;
}

inline std::vector<std::string> sort_by_length_then_lexicographic(std::vector<std::string> words) {
    std::stable_sort(words.begin(), words.end(), [](const auto& left, const auto& right) {
        return left.size() != right.size() ? left.size() < right.size() : left < right;
    });
    return words;
}

inline std::vector<int> set_union_values(std::vector<int> left, std::vector<int> right) {
    std::sort(left.begin(), left.end());
    std::sort(right.begin(), right.end());
    std::vector<int> result;
    std::set_union(left.begin(), left.end(), right.begin(), right.end(), std::back_inserter(result));
    return result;
}

inline std::vector<int> set_difference_values(std::vector<int> left, std::vector<int> right) {
    std::sort(left.begin(), left.end());
    std::sort(right.begin(), right.end());
    std::vector<int> result;
    std::set_difference(left.begin(), left.end(), right.begin(), right.end(), std::back_inserter(result));
    return result;
}

inline void demo(std::ostream& out) {
    LruCache<std::string, int> cache(2);
    cache.put("alpha", 1);
    cache.put("beta", 2);
    (void)cache.get("alpha");
    cache.put("gamma", 3);
    out << "LRU retains alpha=" << cache.contains("alpha")
        << " and beta=" << cache.contains("beta") << '\n';
    BinaryHeap<int> heap;
    for (int value : {7, 1, 9, 2}) heap.push(value);
    out << "min heap pop order:";
    while (!heap.empty()) out << ' ' << *heap.pop();
    out << '\n';
}

} // namespace stl_practice

// -----------------------------------------------------------------------------
// 14. Dynamic programming: memoization, tabulation, and optimized state
// -----------------------------------------------------------------------------
namespace dynamic_programming {

inline long long climb_stairs(unsigned steps) {
    if (steps < 2) return 1;
    long long two_back = 1, one_back = 1;
    for (unsigned step = 2; step <= steps; ++step) {
        const long long current = one_back + two_back;
        two_back = one_back;
        one_back = current;
    }
    return one_back;
}

inline int minimum_coins(const std::vector<int>& coins, int amount) {
    if (amount < 0) throw std::invalid_argument("amount cannot be negative");
    for (int coin : coins) if (coin <= 0) throw std::invalid_argument("coins must be positive");
    const int unreachable = amount + 1;
    std::vector<int> best(static_cast<std::size_t>(amount) + 1, unreachable);
    best[0] = 0;
    for (int value = 1; value <= amount; ++value)
        for (int coin : coins)
            if (coin <= value && best[static_cast<std::size_t>(value - coin)] != unreachable)
                best[static_cast<std::size_t>(value)] = std::min(
                    best[static_cast<std::size_t>(value)], best[static_cast<std::size_t>(value - coin)] + 1);
    return best[static_cast<std::size_t>(amount)] == unreachable ? -1 : best[static_cast<std::size_t>(amount)];
}

inline long long count_coin_combinations(const std::vector<int>& coins, int amount) {
    if (amount < 0) throw std::invalid_argument("amount cannot be negative");
    std::vector<long long> ways(static_cast<std::size_t>(amount) + 1, 0);
    ways[0] = 1;
    for (int coin : coins) {
        if (coin <= 0) throw std::invalid_argument("coins must be positive");
        for (int value = coin; value <= amount; ++value)
            ways[static_cast<std::size_t>(value)] += ways[static_cast<std::size_t>(value - coin)];
    }
    return ways[static_cast<std::size_t>(amount)];
}

inline int longest_common_subsequence(std::string_view left, std::string_view right) {
    std::vector<int> previous(right.size() + 1, 0), current(right.size() + 1, 0);
    for (char a : left) {
        std::fill(current.begin(), current.end(), 0);
        for (std::size_t j = 1; j <= right.size(); ++j)
            current[j] = a == right[j - 1] ? previous[j - 1] + 1 : std::max(previous[j], current[j - 1]);
        previous.swap(current);
    }
    return previous.back();
}

inline int edit_distance(std::string_view left, std::string_view right) {
    std::vector<int> previous(right.size() + 1), current(right.size() + 1);
    std::iota(previous.begin(), previous.end(), 0);
    for (std::size_t i = 1; i <= left.size(); ++i) {
        current[0] = static_cast<int>(i);
        for (std::size_t j = 1; j <= right.size(); ++j) {
            const int substitution = previous[j - 1] + (left[i - 1] == right[j - 1] ? 0 : 1);
            current[j] = std::min({previous[j] + 1, current[j - 1] + 1, substitution});
        }
        previous.swap(current);
    }
    return previous.back();
}

inline int longest_increasing_subsequence(const std::vector<int>& values) {
    std::vector<int> tails;
    for (int value : values) {
        const auto position = std::lower_bound(tails.begin(), tails.end(), value);
        if (position == tails.end()) tails.push_back(value);
        else *position = value;
    }
    return static_cast<int>(tails.size());
}

inline std::vector<int> lis_values(const std::vector<int>& values) {
    if (values.empty()) return {};
    std::vector<int> tail_values, tail_indices, predecessor(values.size(), -1);
    for (std::size_t i = 0; i < values.size(); ++i) {
        auto position = std::lower_bound(tail_values.begin(), tail_values.end(), values[i]);
        const std::size_t length = static_cast<std::size_t>(position - tail_values.begin());
        if (length > 0) predecessor[i] = tail_indices[length - 1];
        if (position == tail_values.end()) {
            tail_values.push_back(values[i]);
            tail_indices.push_back(static_cast<int>(i));
        } else {
            *position = values[i];
            tail_indices[length] = static_cast<int>(i);
        }
    }
    std::vector<int> result;
    for (int index = tail_indices.back(); index >= 0; index = predecessor[static_cast<std::size_t>(index)])
        result.push_back(values[static_cast<std::size_t>(index)]);
    std::reverse(result.begin(), result.end());
    return result;
}

inline int zero_one_knapsack(const std::vector<int>& weights, const std::vector<int>& values, int capacity) {
    if (weights.size() != values.size()) throw std::invalid_argument("weight/value counts differ");
    if (capacity < 0) throw std::invalid_argument("capacity cannot be negative");
    std::vector<int> best(static_cast<std::size_t>(capacity) + 1, 0);
    for (std::size_t item = 0; item < weights.size(); ++item) {
        if (weights[item] < 0) throw std::invalid_argument("weights cannot be negative");
        for (int remaining = capacity; remaining >= weights[item]; --remaining)
            best[static_cast<std::size_t>(remaining)] = std::max(
                best[static_cast<std::size_t>(remaining)],
                best[static_cast<std::size_t>(remaining - weights[item])] + values[item]);
    }
    return best[static_cast<std::size_t>(capacity)];
}

inline int minimum_path_sum(const std::vector<std::vector<int>>& grid) {
    if (grid.empty() || grid.front().empty()) return 0;
    const std::size_t rows = grid.size(), columns = grid.front().size();
    for (const auto& row : grid) if (row.size() != columns) throw std::invalid_argument("grid must be rectangular");
    std::vector<long long> best(columns, std::numeric_limits<long long>::max());
    best[0] = 0;
    for (std::size_t row = 0; row < rows; ++row) {
        for (std::size_t column = 0; column < columns; ++column) {
            const long long from_above = best[column];
            const long long from_left = column == 0 ? std::numeric_limits<long long>::max() : best[column - 1];
            best[column] = std::min(from_above, from_left) + grid[row][column];
        }
    }
    return static_cast<int>(best.back());
}

inline int maximum_non_adjacent_sum(const std::vector<int>& values) {
    int two_back = 0, one_back = 0;
    for (int value : values) {
        const int current = std::max(one_back, two_back + value);
        two_back = one_back;
        one_back = current;
    }
    return one_back;
}

inline int max_falling_path_sum(const std::vector<std::vector<int>>& matrix) {
    if (matrix.empty() || matrix.front().empty()) return 0;
    const std::size_t columns = matrix.front().size();
    for (const auto& row : matrix) if (row.size() != columns) throw std::invalid_argument("matrix must be rectangular");
    std::vector<int> previous = matrix.front();
    for (std::size_t row = 1; row < matrix.size(); ++row) {
        std::vector<int> current(columns, std::numeric_limits<int>::min());
        for (std::size_t column = 0; column < columns; ++column) {
            current[column] = previous[column] + matrix[row][column];
            if (column > 0) current[column] = std::max(current[column], previous[column - 1] + matrix[row][column]);
            if (column + 1 < columns) current[column] = std::max(current[column], previous[column + 1] + matrix[row][column]);
        }
        previous.swap(current);
    }
    return *std::max_element(previous.begin(), previous.end());
}

inline void demo(std::ostream& out) {
    out << "LCS(‘stone’, ‘longest’) = " << longest_common_subsequence("stone", "longest") << '\n';
    out << "coins for 11 from {1, 5, 7}: " << minimum_coins({1, 5, 7}, 11) << '\n';
    out << "LIS length: " << longest_increasing_subsequence({10, 9, 2, 5, 3, 7, 101, 18}) << '\n';
}

} // namespace dynamic_programming

// -----------------------------------------------------------------------------
// 15. Object-oriented design: encapsulation, inheritance, and polymorphism
// -----------------------------------------------------------------------------
namespace object_oriented {

class Rectangle {
    double width_;
    double height_;
public:
    Rectangle(double width, double height) : width_(width), height_(height) {
        if (width < 0 || height < 0) throw std::invalid_argument("dimensions cannot be negative");
    }
    double width() const noexcept { return width_; }
    double height() const noexcept { return height_; }
    double area() const noexcept { return width_ * height_; }
    double perimeter() const noexcept { return 2 * (width_ + height_); }
    void resize(double width, double height) {
        if (width < 0 || height < 0) throw std::invalid_argument("dimensions cannot be negative");
        width_ = width;
        height_ = height;
    }
};

class Student {
    std::string name_;
    std::vector<double> marks_;
public:
    Student(std::string name, std::vector<double> marks)
        : name_(std::move(name)), marks_(std::move(marks)) {
        if (name_.empty()) throw std::invalid_argument("student name cannot be empty");
        for (double mark : marks_)
            if (mark < 0 || mark > 100) throw std::out_of_range("marks must be in [0, 100]");
    }
    const std::string& name() const noexcept { return name_; }
    double average() const {
        if (marks_.empty()) return 0;
        return std::accumulate(marks_.begin(), marks_.end(), 0.0) / marks_.size();
    }
    std::string grade() const { return basics::grade_from_percentage(average()); }
    bool passed(double threshold = 40) const { return average() >= threshold; }
};

class Account {
    std::string owner_;
    long long balance_;
public:
    Account(std::string owner, long long opening_balance = 0)
        : owner_(std::move(owner)), balance_(opening_balance) {
        if (owner_.empty() || opening_balance < 0) throw std::invalid_argument("invalid account details");
    }
    virtual ~Account() = default;
    const std::string& owner() const noexcept { return owner_; }
    long long balance() const noexcept { return balance_; }
    virtual long long withdrawal_limit() const noexcept { return balance_; }
    bool deposit(long long amount) {
        if (amount <= 0 || balance_ > std::numeric_limits<long long>::max() - amount) return false;
        balance_ += amount;
        return true;
    }
    virtual bool withdraw(long long amount) {
        if (amount <= 0 || amount > withdrawal_limit()) return false;
        balance_ -= amount;
        return true;
    }
};

class SavingsAccount : public Account {
    double annual_rate_;
public:
    SavingsAccount(std::string owner, long long balance, double annual_rate)
        : Account(std::move(owner), balance), annual_rate_(annual_rate) {
        if (annual_rate < 0) throw std::invalid_argument("interest rate cannot be negative");
    }
    double annual_rate() const noexcept { return annual_rate_; }
    long long interest_for_one_year() const {
        return static_cast<long long>(balance() * annual_rate_ / 100.0);
    }
};

class CheckingAccount : public Account {
    long long overdraft_limit_;
public:
    CheckingAccount(std::string owner, long long balance, long long overdraft_limit)
        : Account(std::move(owner), balance), overdraft_limit_(overdraft_limit) {
        if (overdraft_limit < 0) throw std::invalid_argument("overdraft limit cannot be negative");
    }
    long long withdrawal_limit() const noexcept override { return balance() + overdraft_limit_; }
};

class Shape {
public:
    virtual ~Shape() = default;
    virtual double area() const = 0;
    virtual double perimeter() const = 0;
    virtual std::string_view name() const noexcept = 0;
};

class Circle final : public Shape {
    double radius_;
public:
    explicit Circle(double radius) : radius_(radius) {
        if (radius < 0) throw std::invalid_argument("radius cannot be negative");
    }
    double area() const override { return basics::circle_area(radius_); }
    double perimeter() const override { return 2 * 3.14159265358979323846 * radius_; }
    std::string_view name() const noexcept override { return "circle"; }
};

class Triangle final : public Shape {
    double a_, b_, c_;
public:
    Triangle(double a, double b, double c) : a_(a), b_(b), c_(c) {
        if (basics::classify_triangle(a, b, c) == "invalid")
            throw std::invalid_argument("invalid triangle sides");
    }
    double area() const override {
        const double semiperimeter = perimeter() / 2;
        return std::sqrt(semiperimeter * (semiperimeter - a_) * (semiperimeter - b_) * (semiperimeter - c_));
    }
    double perimeter() const override { return a_ + b_ + c_; }
    std::string_view name() const noexcept override { return "triangle"; }
};

class Logger {
public:
    virtual ~Logger() = default;
    virtual void write(std::string_view message) = 0;
};

class ConsoleLogger : public Logger {
    std::ostream& output_;
public:
    explicit ConsoleLogger(std::ostream& output) : output_(output) {}
    void write(std::string_view message) override { output_ << message << '\n'; }
};

class MemoryLogger : public Logger {
    std::vector<std::string> messages_;
public:
    void write(std::string_view message) override { messages_.emplace_back(message); }
    const std::vector<std::string>& messages() const noexcept { return messages_; }
};

inline void demo(std::ostream& out) {
    std::vector<std::unique_ptr<Shape>> shapes;
    shapes.push_back(std::make_unique<Circle>(2));
    shapes.push_back(std::make_unique<Triangle>(3, 4, 5));
    for (const auto& shape : shapes)
        out << shape->name() << " area=" << shape->area() << '\n';
    Student student("Mira", {92, 86, 94});
    out << student.name() << " average=" << student.average() << " grade=" << student.grade() << '\n';
}

} // namespace object_oriented

// -----------------------------------------------------------------------------
// 16. Modern C++: templates, RAII, variants, optional values, and algorithms
// -----------------------------------------------------------------------------
namespace modern_cpp {

template <class T>
constexpr const T& clamp_value(const T& value, const T& low, const T& high) {
    return value < low ? low : (high < value ? high : value);
}

template <class T>
std::vector<T> make_range(T first, T last, T step) {
    if (step == T{}) throw std::invalid_argument("range step cannot be zero");
    std::vector<T> result;
    if (step > T{}) {
        for (T value = first; value < last; value += step) result.push_back(value);
    } else {
        for (T value = first; value > last; value += step) result.push_back(value);
    }
    return result;
}

template <class T, class U>
auto add(T&& left, U&& right) -> decltype(std::forward<T>(left) + std::forward<U>(right)) {
    return std::forward<T>(left) + std::forward<U>(right);
}

template <class Iterator, class Predicate>
std::size_t count_if_manual(Iterator first, Iterator last, Predicate predicate) {
    std::size_t count = 0;
    for (; first != last; ++first) if (predicate(*first)) ++count;
    return count;
}

template <class T>
class Box {
    T value_;
public:
    template <class U>
    explicit Box(U&& value) : value_(std::forward<U>(value)) {}
    const T& get() const noexcept { return value_; }
    T& get() noexcept { return value_; }
    template <class Function>
    auto map(Function function) const -> Box<decltype(function(value_))> {
        return Box<decltype(function(value_))>(function(value_));
    }
};

class UniqueBuffer {
    std::unique_ptr<int[]> data_;
    std::size_t size_;
public:
    explicit UniqueBuffer(std::size_t size)
        : data_(size == 0 ? nullptr : std::make_unique<int[]>(size)), size_(size) {}
    std::size_t size() const noexcept { return size_; }
    int& at(std::size_t index) {
        if (index >= size_) throw std::out_of_range("buffer index outside range");
        return data_[index];
    }
    const int& at(std::size_t index) const {
        if (index >= size_) throw std::out_of_range("buffer index outside range");
        return data_[index];
    }
};

class ScopeTimer {
    using Clock = std::chrono::steady_clock;
    std::string label_;
    std::ostream& output_;
    Clock::time_point started_;
public:
    ScopeTimer(std::string label, std::ostream& output)
        : label_(std::move(label)), output_(output), started_(Clock::now()) {}
    ScopeTimer(const ScopeTimer&) = delete;
    ScopeTimer& operator=(const ScopeTimer&) = delete;
    ~ScopeTimer() {
        const auto elapsed = std::chrono::duration_cast<std::chrono::microseconds>(Clock::now() - started_);
        output_ << label_ << " took " << elapsed.count() << " us\n";
    }
};

using JsonScalar = std::variant<std::nullptr_t, bool, double, std::string>;

inline std::string describe_scalar(const JsonScalar& value) {
    return std::visit([](const auto& item) -> std::string {
        using T = std::decay_t<decltype(item)>;
        if constexpr (std::is_same_v<T, std::nullptr_t>) return "null";
        else if constexpr (std::is_same_v<T, bool>) return item ? "true" : "false";
        else if constexpr (std::is_same_v<T, std::string>) return '"' + item + '"';
        else { std::ostringstream out; out << item; return out.str(); }
    }, value);
}

inline std::optional<double> safe_divide(double numerator, double denominator) noexcept {
    if (denominator == 0.0) return std::nullopt;
    return numerator / denominator;
}

inline auto make_multiplier(int factor) {
    return [factor](int value) { return factor * value; };
}

inline std::vector<int> transform_values(const std::vector<int>& values,
                                         const std::function<int(int)>& transform) {
    std::vector<int> result;
    result.reserve(values.size());
    std::transform(values.begin(), values.end(), std::back_inserter(result), transform);
    return result;
}

inline std::vector<int> filter_values(const std::vector<int>& values,
                                      const std::function<bool(int)>& predicate) {
    std::vector<int> result;
    std::copy_if(values.begin(), values.end(), std::back_inserter(result), predicate);
    return result;
}

inline std::string join(const std::vector<std::string>& values, std::string_view separator) {
    std::ostringstream output;
    for (std::size_t i = 0; i < values.size(); ++i) {
        if (i != 0) output << separator;
        output << values[i];
    }
    return output.str();
}

struct Point {
    double x = 0;
    double y = 0;
    friend Point operator+(Point left, Point right) { return {left.x + right.x, left.y + right.y}; }
    friend bool operator==(Point left, Point right) { return left.x == right.x && left.y == right.y; }
};

inline double distance(Point first, Point second) {
    return std::hypot(first.x - second.x, first.y - second.y);
}

inline void demo(std::ostream& out) {
    const auto triple = make_multiplier(3);
    out << "3 * 14 = " << triple(14) << '\n';
    const JsonScalar value = std::string("ready");
    out << "variant: " << describe_scalar(value) << '\n';
    out << "distance: " << distance({0, 0}, {3, 4}) << '\n';
}

} // namespace modern_cpp

// -----------------------------------------------------------------------------
// 17. Applied problems: billing, inventory, scheduling, and text reports
// -----------------------------------------------------------------------------
namespace applied {

struct BillLine {
    std::string description;
    unsigned quantity;
    long long unit_price_cents;
};

inline long long subtotal_cents(const std::vector<BillLine>& lines) {
    long long total = 0;
    for (const auto& line : lines) {
        if (line.description.empty() || line.unit_price_cents < 0)
            throw std::invalid_argument("invalid bill line");
        if (line.quantity != 0 && line.unit_price_cents >
            (std::numeric_limits<long long>::max() - total) / line.quantity)
            throw std::overflow_error("bill total overflow");
        total += static_cast<long long>(line.quantity) * line.unit_price_cents;
    }
    return total;
}

inline long long tax_cents(long long subtotal, unsigned basis_points) {
    if (subtotal < 0) throw std::invalid_argument("subtotal cannot be negative");
    return (subtotal * basis_points + 5000) / 10000;
}

inline std::string format_money(long long cents) {
    const bool negative = cents < 0;
    const unsigned long long magnitude = negative
        ? static_cast<unsigned long long>(-(cents + 1)) + 1
        : static_cast<unsigned long long>(cents);
    std::ostringstream output;
    if (negative) output << '-';
    output << '$' << magnitude / 100 << '.' << std::setw(2) << std::setfill('0') << magnitude % 100;
    return output.str();
}

struct Product {
    std::string sku;
    std::string name;
    unsigned quantity = 0;
    long long price_cents = 0;
};

class Inventory {
    std::map<std::string, Product> products_;
public:
    void add(Product product) {
        if (product.sku.empty() || product.name.empty() || product.price_cents < 0)
            throw std::invalid_argument("invalid product");
        if (!products_.emplace(product.sku, std::move(product)).second)
            throw std::invalid_argument("duplicate SKU");
    }
    const Product* find(std::string_view sku) const {
        const auto found = products_.find(std::string(sku));
        return found == products_.end() ? nullptr : &found->second;
    }
    bool sell(std::string_view sku, unsigned count) {
        auto found = products_.find(std::string(sku));
        if (found == products_.end() || count == 0 || found->second.quantity < count) return false;
        found->second.quantity -= count;
        return true;
    }
    bool restock(std::string_view sku, unsigned count) {
        auto found = products_.find(std::string(sku));
        if (found == products_.end() || count > std::numeric_limits<unsigned>::max() - found->second.quantity)
            return false;
        found->second.quantity += count;
        return true;
    }
    std::vector<Product> low_stock(unsigned threshold) const {
        std::vector<Product> result;
        for (const auto& [sku, product] : products_) {
            (void)sku;
            if (product.quantity <= threshold) result.push_back(product);
        }
        return result;
    }
};

struct Meeting {
    int start_minute;
    int end_minute;
    std::string title;
};

inline bool can_schedule(const std::vector<Meeting>& meetings) {
    auto ordered = meetings;
    for (const auto& meeting : ordered)
        if (meeting.start_minute < 0 || meeting.end_minute <= meeting.start_minute ||
            meeting.end_minute > 24 * 60) return false;
    std::sort(ordered.begin(), ordered.end(), [](const Meeting& a, const Meeting& b) {
        return a.start_minute < b.start_minute;
    });
    for (std::size_t i = 1; i < ordered.size(); ++i)
        if (ordered[i].start_minute < ordered[i - 1].end_minute) return false;
    return true;
}

inline std::vector<Meeting> select_maximum_meetings(std::vector<Meeting> meetings) {
    for (const auto& meeting : meetings)
        if (meeting.start_minute < 0 || meeting.end_minute <= meeting.start_minute)
            throw std::invalid_argument("invalid meeting interval");
    std::sort(meetings.begin(), meetings.end(), [](const Meeting& a, const Meeting& b) {
        return a.end_minute < b.end_minute;
    });
    std::vector<Meeting> selected;
    int last_end = -1;
    for (const auto& meeting : meetings) {
        if (meeting.start_minute >= last_end) {
            selected.push_back(meeting);
            last_end = meeting.end_minute;
        }
    }
    return selected;
}

inline std::map<std::string, std::size_t> word_report(std::string_view text) {
    std::map<std::string, std::size_t> counts;
    std::string word;
    for (char ch : text) {
        if (std::isalnum(static_cast<unsigned char>(ch)))
            word.push_back(static_cast<char>(std::tolower(static_cast<unsigned char>(ch))));
        else if (!word.empty()) {
            ++counts[word];
            word.clear();
        }
    }
    if (!word.empty()) ++counts[word];
    return counts;
}

inline std::string csv_escape(std::string_view field) {
    const bool quote = field.find_first_of(",\"\r\n") != std::string_view::npos;
    if (!quote) return std::string(field);
    std::string result = "\"";
    for (char ch : field) {
        result.push_back(ch);
        if (ch == '"') result.push_back('"');
    }
    result.push_back('"');
    return result;
}

inline std::string csv_row(const std::vector<std::string>& fields) {
    std::ostringstream output;
    for (std::size_t i = 0; i < fields.size(); ++i) {
        if (i != 0) output << ',';
        output << csv_escape(fields[i]);
    }
    return output.str();
}

inline void demo(std::ostream& out) {
    const std::vector<BillLine> bill{{"Notebook", 3, 249}, {"Pen", 2, 99}};
    const auto subtotal = subtotal_cents(bill);
    out << "subtotal " << format_money(subtotal) << ", with 8.25% tax "
        << format_money(subtotal + tax_cents(subtotal, 825)) << '\n';
    out << csv_row({"sku", "name", "note: 2, pack"}) << '\n';
}

} // namespace applied

// -----------------------------------------------------------------------------
// 18. Practice bank: solve each prompt, then compare the two suggested approaches
// -----------------------------------------------------------------------------
namespace practice_bank {

struct Question {
    std::string_view id;
    std::string_view topic;
    std::string_view difficulty;
    std::string_view title;
    std::string_view task;
    std::string_view method;
    std::string_view signature;
    std::string_view sample;
    std::string_view expected;
    std::string_view extension;
};

inline const std::vector<Question>& all() {
    static const std::vector<Question> questions{
        {
            "Q001",
            "Basics",
            "Easy",
            "Classify a number",
            "Implement the stated behavior and document edge cases.",
            "if-else chain",
            "int classify(int value)",
            "-8",
            "negative",
            "Add zero and positive cases."
        },
        {
            "Q002",
            "Basics",
            "Easy",
            "Classify a number",
            "Implement the stated behavior and document edge cases.",
            "sign arithmetic",
            "int classify(int value)",
            "-8",
            "negative",
            "Add zero and positive cases."
        },
        {
            "Q003",
            "Basics",
            "Easy",
            "Leap year",
            "Implement the stated behavior and document edge cases.",
            "divisibility rules",
            "bool leap_year(int year)",
            "2000",
            "true",
            "Check 1900 and 2024."
        },
        {
            "Q004",
            "Basics",
            "Easy",
            "Leap year",
            "Implement the stated behavior and document edge cases.",
            "helper predicate",
            "bool leap_year(int year)",
            "2000",
            "true",
            "Check 1900 and 2024."
        },
        {
            "Q005",
            "Basics",
            "Easy",
            "Triangle classification",
            "Implement the stated behavior and document edge cases.",
            "ordered conditions",
            "std::string triangle(double a, double b, double c)",
            "3 3 5",
            "isosceles",
            "Reject impossible side lengths."
        },
        {
            "Q006",
            "Basics",
            "Easy",
            "Triangle classification",
            "Implement the stated behavior and document edge cases.",
            "sort the three sides",
            "std::string triangle(double a, double b, double c)",
            "3 3 5",
            "isosceles",
            "Reject impossible side lengths."
        },
        {
            "Q007",
            "Basics",
            "Easy",
            "Grade report",
            "Implement the stated behavior and document edge cases.",
            "if-else ladder",
            "char grade(double percent)",
            "84",
            "B",
            "Define boundary behavior at 40, 60, 70, 80, and 90."
        },
        {
            "Q008",
            "Basics",
            "Easy",
            "Grade report",
            "Implement the stated behavior and document edge cases.",
            "threshold search",
            "char grade(double percent)",
            "84",
            "B",
            "Define boundary behavior at 40, 60, 70, 80, and 90."
        },
        {
            "Q009",
            "Basics",
            "Easy",
            "Electricity bill",
            "Implement the stated behavior and document edge cases.",
            "unit-by-unit loop",
            "long long bill_units(int units)",
            "120",
            "tiered total",
            "Use rates 5, 7, and 10 cents per unit across stated tiers."
        },
        {
            "Q010",
            "Basics",
            "Easy",
            "Electricity bill",
            "Implement the stated behavior and document edge cases.",
            "cumulative tier formula",
            "long long bill_units(int units)",
            "120",
            "tiered total",
            "Use rates 5, 7, and 10 cents per unit across stated tiers."
        },
        {
            "Q011",
            "Basics",
            "Easy",
            "Convert seconds",
            "Implement the stated behavior and document edge cases.",
            "repeated division",
            "std::array<int, 3> hms(int seconds)",
            "3661",
            "1 1 1",
            "Reject negative duration."
        },
        {
            "Q012",
            "Basics",
            "Easy",
            "Convert seconds",
            "Implement the stated behavior and document edge cases.",
            "quotient and remainder",
            "std::array<int, 3> hms(int seconds)",
            "3661",
            "1 1 1",
            "Reject negative duration."
        },
        {
            "Q013",
            "Basics",
            "Easy",
            "Swap without helper",
            "Implement the stated behavior and document edge cases.",
            "temporary variable",
            "std::pair<int,int> swap_values(int a, int b)",
            "4 9",
            "9 4",
            "Compare temporary, arithmetic, and XOR swaps."
        },
        {
            "Q014",
            "Basics",
            "Easy",
            "Swap without helper",
            "Implement the stated behavior and document edge cases.",
            "structured binding with std::swap",
            "std::pair<int,int> swap_values(int a, int b)",
            "4 9",
            "9 4",
            "Compare temporary, arithmetic, and XOR swaps."
        },
        {
            "Q015",
            "Basics",
            "Medium",
            "Calendar weekday",
            "Implement the stated behavior and document edge cases.",
            "count days from epoch",
            "int weekday(int year, int month, int day)",
            "2024 1 1",
            "Monday",
            "Validate month length and leap February."
        },
        {
            "Q016",
            "Basics",
            "Medium",
            "Calendar weekday",
            "Implement the stated behavior and document edge cases.",
            "Zeller congruence",
            "int weekday(int year, int month, int day)",
            "2024 1 1",
            "Monday",
            "Validate month length and leap February."
        },
        {
            "Q017",
            "Basics",
            "Medium",
            "Quadratic roots",
            "Implement the stated behavior and document edge cases.",
            "direct discriminant cases",
            "std::vector<double> roots(double a, double b, double c)",
            "1 -3 2",
            "1 2",
            "Handle linear and complex cases in a documented way."
        },
        {
            "Q018",
            "Basics",
            "Medium",
            "Quadratic roots",
            "Implement the stated behavior and document edge cases.",
            "stable q-formula",
            "std::vector<double> roots(double a, double b, double c)",
            "1 -3 2",
            "1 2",
            "Handle linear and complex cases in a documented way."
        },
        {
            "Q019",
            "Basics",
            "Easy",
            "Menu calculator",
            "Implement the stated behavior and document edge cases.",
            "switch statement",
            "std::optional<double> calculate(double a, char op, double b)",
            "8 / 2",
            "4",
            "Return no value for invalid operator or zero divisor."
        },
        {
            "Q020",
            "Basics",
            "Easy",
            "Menu calculator",
            "Implement the stated behavior and document edge cases.",
            "operation dispatch map",
            "std::optional<double> calculate(double a, char op, double b)",
            "8 / 2",
            "4",
            "Return no value for invalid operator or zero divisor."
        },
        {
            "Q021",
            "Math",
            "Easy",
            "Prime test",
            "Implement the stated behavior and document edge cases.",
            "test every divisor",
            "bool is_prime(unsigned n)",
            "97",
            "true",
            "Handle values below two."
        },
        {
            "Q022",
            "Math",
            "Easy",
            "Prime test",
            "Implement the stated behavior and document edge cases.",
            "test odd divisors through sqrt",
            "bool is_prime(unsigned n)",
            "97",
            "true",
            "Handle values below two."
        },
        {
            "Q023",
            "Math",
            "Easy",
            "GCD",
            "Implement the stated behavior and document edge cases.",
            "repeated subtraction",
            "unsigned gcd(unsigned a, unsigned b)",
            "48 18",
            "6",
            "Support zero arguments."
        },
        {
            "Q024",
            "Math",
            "Easy",
            "GCD",
            "Implement the stated behavior and document edge cases.",
            "Euclid remainder",
            "unsigned gcd(unsigned a, unsigned b)",
            "48 18",
            "6",
            "Support zero arguments."
        },
        {
            "Q025",
            "Math",
            "Easy",
            "LCM",
            "Implement the stated behavior and document edge cases.",
            "factor pairs",
            "unsigned lcm(unsigned a, unsigned b)",
            "12 18",
            "36",
            "Avoid overflow before multiplication."
        },
        {
            "Q026",
            "Math",
            "Easy",
            "LCM",
            "Implement the stated behavior and document edge cases.",
            "divide by gcd first",
            "unsigned lcm(unsigned a, unsigned b)",
            "12 18",
            "36",
            "Avoid overflow before multiplication."
        },
        {
            "Q027",
            "Math",
            "Easy",
            "Factorial",
            "Implement the stated behavior and document edge cases.",
            "recursive definition",
            "std::optional<unsigned long long> factorial(unsigned n)",
            "5",
            "120",
            "Report overflow rather than wrapping."
        },
        {
            "Q028",
            "Math",
            "Easy",
            "Factorial",
            "Implement the stated behavior and document edge cases.",
            "checked iterative product",
            "std::optional<unsigned long long> factorial(unsigned n)",
            "5",
            "120",
            "Report overflow rather than wrapping."
        },
        {
            "Q029",
            "Math",
            "Easy",
            "Fibonacci term",
            "Implement the stated behavior and document edge cases.",
            "plain recursion",
            "unsigned long long fib(unsigned n)",
            "10",
            "55",
            "Explain overflow limits in the API contract."
        },
        {
            "Q030",
            "Math",
            "Easy",
            "Fibonacci term",
            "Implement the stated behavior and document edge cases.",
            "iterative two-value state",
            "unsigned long long fib(unsigned n)",
            "10",
            "55",
            "Explain overflow limits in the API contract."
        },
        {
            "Q031",
            "Math",
            "Easy",
            "Armstrong number",
            "Implement the stated behavior and document edge cases.",
            "string digit traversal",
            "bool armstrong(unsigned n)",
            "153",
            "true",
            "Count digits before summing powers."
        },
        {
            "Q032",
            "Math",
            "Easy",
            "Armstrong number",
            "Implement the stated behavior and document edge cases.",
            "numeric digit extraction",
            "bool armstrong(unsigned n)",
            "153",
            "true",
            "Count digits before summing powers."
        },
        {
            "Q033",
            "Math",
            "Easy",
            "Perfect number",
            "Implement the stated behavior and document edge cases.",
            "enumerate all smaller divisors",
            "bool perfect(unsigned n)",
            "28",
            "true",
            "Exclude the number itself from proper divisors."
        },
        {
            "Q034",
            "Math",
            "Easy",
            "Perfect number",
            "Implement the stated behavior and document edge cases.",
            "paired divisor scan",
            "bool perfect(unsigned n)",
            "28",
            "true",
            "Exclude the number itself from proper divisors."
        },
        {
            "Q035",
            "Math",
            "Easy",
            "Decimal to binary",
            "Implement the stated behavior and document edge cases.",
            "repeated division",
            "std::string binary(unsigned n)",
            "13",
            "1101",
            "Represent zero correctly."
        },
        {
            "Q036",
            "Math",
            "Easy",
            "Decimal to binary",
            "Implement the stated behavior and document edge cases.",
            "bit extraction",
            "std::string binary(unsigned n)",
            "13",
            "1101",
            "Represent zero correctly."
        },
        {
            "Q037",
            "Math",
            "Medium",
            "Pascal row",
            "Implement the stated behavior and document edge cases.",
            "build all preceding rows",
            "std::vector<unsigned> pascal(unsigned row)",
            "4",
            "1 4 6 4 1",
            "Avoid floating-point binomial coefficients."
        },
        {
            "Q038",
            "Math",
            "Medium",
            "Pascal row",
            "Implement the stated behavior and document edge cases.",
            "update a single row in place",
            "std::vector<unsigned> pascal(unsigned row)",
            "4",
            "1 4 6 4 1",
            "Avoid floating-point binomial coefficients."
        },
        {
            "Q039",
            "Math",
            "Medium",
            "Count trailing zeroes",
            "Implement the stated behavior and document edge cases.",
            "count factors of five",
            "unsigned zeros_in_factorial(unsigned n)",
            "100",
            "24",
            "Do not construct n factorial."
        },
        {
            "Q040",
            "Math",
            "Medium",
            "Count trailing zeroes",
            "Implement the stated behavior and document edge cases.",
            "sum powers of five",
            "unsigned zeros_in_factorial(unsigned n)",
            "100",
            "24",
            "Do not construct n factorial."
        },
        {
            "Q041",
            "Strings",
            "Easy",
            "Palindrome",
            "Implement the stated behavior and document edge cases.",
            "reverse and compare",
            "bool palindrome(std::string_view text)",
            "level",
            "true",
            "Decide whether whitespace is significant."
        },
        {
            "Q042",
            "Strings",
            "Easy",
            "Palindrome",
            "Implement the stated behavior and document edge cases.",
            "two pointers",
            "bool palindrome(std::string_view text)",
            "level",
            "true",
            "Decide whether whitespace is significant."
        },
        {
            "Q043",
            "Strings",
            "Easy",
            "Case-insensitive palindrome",
            "Implement the stated behavior and document edge cases.",
            "normalize then reverse",
            "bool relaxed_palindrome(std::string_view text)",
            "A man, a plan, a canal: Panama",
            "true",
            "Ignore punctuation and spaces."
        },
        {
            "Q044",
            "Strings",
            "Easy",
            "Case-insensitive palindrome",
            "Implement the stated behavior and document edge cases.",
            "two filtered pointers",
            "bool relaxed_palindrome(std::string_view text)",
            "A man, a plan, a canal: Panama",
            "true",
            "Ignore punctuation and spaces."
        },
        {
            "Q045",
            "Strings",
            "Easy",
            "Anagram check",
            "Implement the stated behavior and document edge cases.",
            "sort copies",
            "bool anagram(std::string_view a, std::string_view b)",
            "listen silent",
            "true",
            "Support repeated characters."
        },
        {
            "Q046",
            "Strings",
            "Easy",
            "Anagram check",
            "Implement the stated behavior and document edge cases.",
            "frequency table",
            "bool anagram(std::string_view a, std::string_view b)",
            "listen silent",
            "true",
            "Support repeated characters."
        },
        {
            "Q047",
            "Strings",
            "Easy",
            "First unique character",
            "Implement the stated behavior and document edge cases.",
            "nested scan",
            "std::optional<char> first_unique(std::string_view text)",
            "swiss",
            "w",
            "Return empty when no unique character exists."
        },
        {
            "Q048",
            "Strings",
            "Easy",
            "First unique character",
            "Implement the stated behavior and document edge cases.",
            "count then scan",
            "std::optional<char> first_unique(std::string_view text)",
            "swiss",
            "w",
            "Return empty when no unique character exists."
        },
        {
            "Q049",
            "Strings",
            "Easy",
            "Reverse words",
            "Implement the stated behavior and document edge cases.",
            "tokenize and reverse",
            "std::string reverse_words(std::string_view text)",
            "one two three",
            "three two one",
            "Collapse repeated whitespace."
        },
        {
            "Q050",
            "Strings",
            "Easy",
            "Reverse words",
            "Implement the stated behavior and document edge cases.",
            "reverse ranges in place",
            "std::string reverse_words(std::string_view text)",
            "one two three",
            "three two one",
            "Collapse repeated whitespace."
        },
        {
            "Q051",
            "Strings",
            "Medium",
            "Run-length encoding",
            "Implement the stated behavior and document edge cases.",
            "scan each run",
            "std::string encode(std::string_view text)",
            "aaabbc",
            "a3b2c1",
            "Preserve a run count of one or omit it consistently."
        },
        {
            "Q052",
            "Strings",
            "Medium",
            "Run-length encoding",
            "Implement the stated behavior and document edge cases.",
            "stream output during scan",
            "std::string encode(std::string_view text)",
            "aaabbc",
            "a3b2c1",
            "Preserve a run count of one or omit it consistently."
        },
        {
            "Q053",
            "Strings",
            "Medium",
            "Longest unique substring",
            "Implement the stated behavior and document edge cases.",
            "enumerate substrings",
            "std::size_t longest_unique(std::string_view text)",
            "abcabcbb",
            "3",
            "Return zero for empty input."
        },
        {
            "Q054",
            "Strings",
            "Medium",
            "Longest unique substring",
            "Implement the stated behavior and document edge cases.",
            "sliding window with last positions",
            "std::size_t longest_unique(std::string_view text)",
            "abcabcbb",
            "3",
            "Return zero for empty input."
        },
        {
            "Q055",
            "Strings",
            "Easy",
            "String rotation",
            "Implement the stated behavior and document edge cases.",
            "try every offset",
            "bool rotation(std::string_view a, std::string_view b)",
            "waterbottle erbottlewat",
            "true",
            "Require equal lengths."
        },
        {
            "Q056",
            "Strings",
            "Easy",
            "String rotation",
            "Implement the stated behavior and document edge cases.",
            "search b inside a+a",
            "bool rotation(std::string_view a, std::string_view b)",
            "waterbottle erbottlewat",
            "true",
            "Require equal lengths."
        },
        {
            "Q057",
            "Strings",
            "Easy",
            "Common prefix",
            "Implement the stated behavior and document edge cases.",
            "shrink against each word",
            "std::string common_prefix(const std::vector<std::string>& words)",
            "flower flow flight",
            "fl",
            "Handle empty input and an empty member."
        },
        {
            "Q058",
            "Strings",
            "Easy",
            "Common prefix",
            "Implement the stated behavior and document edge cases.",
            "sort then compare endpoints",
            "std::string common_prefix(const std::vector<std::string>& words)",
            "flower flow flight",
            "fl",
            "Handle empty input and an empty member."
        },
        {
            "Q059",
            "Strings",
            "Medium",
            "Substring search",
            "Implement the stated behavior and document edge cases.",
            "check every start",
            "std::vector<std::size_t> find_all(std::string_view text, std::string_view pattern)",
            "aaaa aa",
            "0 1 2",
            "Define empty-pattern behavior."
        },
        {
            "Q060",
            "Strings",
            "Medium",
            "Substring search",
            "Implement the stated behavior and document edge cases.",
            "KMP prefix table",
            "std::vector<std::size_t> find_all(std::string_view text, std::string_view pattern)",
            "aaaa aa",
            "0 1 2",
            "Define empty-pattern behavior."
        },
        {
            "Q061",
            "Strings",
            "Easy",
            "Balanced brackets",
            "Implement the stated behavior and document edge cases.",
            "repeated erase adjacent pairs",
            "bool balanced(std::string_view expression)",
            "{[()]}",
            "true",
            "Reject mismatched bracket types."
        },
        {
            "Q062",
            "Strings",
            "Easy",
            "Balanced brackets",
            "Implement the stated behavior and document edge cases.",
            "stack expected closers",
            "bool balanced(std::string_view expression)",
            "{[()]}",
            "true",
            "Reject mismatched bracket types."
        },
        {
            "Q063",
            "Arrays",
            "Easy",
            "Second distinct maximum",
            "Implement the stated behavior and document edge cases.",
            "sort unique copy",
            "std::optional<int> second_max(const std::vector<int>& values)",
            "5 5 2 9",
            "5",
            "Return empty with fewer than two distinct values."
        },
        {
            "Q064",
            "Arrays",
            "Easy",
            "Second distinct maximum",
            "Implement the stated behavior and document edge cases.",
            "track two candidates",
            "std::optional<int> second_max(const std::vector<int>& values)",
            "5 5 2 9",
            "5",
            "Return empty with fewer than two distinct values."
        },
        {
            "Q065",
            "Arrays",
            "Easy",
            "Move zeroes",
            "Implement the stated behavior and document edge cases.",
            "stable partition",
            "void move_zeroes(std::vector<int>& values)",
            "0 1 0 3 12",
            "1 3 12 0 0",
            "Preserve nonzero relative order."
        },
        {
            "Q066",
            "Arrays",
            "Easy",
            "Move zeroes",
            "Implement the stated behavior and document edge cases.",
            "write index then fill tail",
            "void move_zeroes(std::vector<int>& values)",
            "0 1 0 3 12",
            "1 3 12 0 0",
            "Preserve nonzero relative order."
        },
        {
            "Q067",
            "Arrays",
            "Easy",
            "Rotate array",
            "Implement the stated behavior and document edge cases.",
            "temporary buffer",
            "void rotate_right(std::vector<int>& values, std::size_t k)",
            "1 2 3 4 5; k=2",
            "4 5 1 2 3",
            "Handle empty vector and k larger than size."
        },
        {
            "Q068",
            "Arrays",
            "Easy",
            "Rotate array",
            "Implement the stated behavior and document edge cases.",
            "three reversals",
            "void rotate_right(std::vector<int>& values, std::size_t k)",
            "1 2 3 4 5; k=2",
            "4 5 1 2 3",
            "Handle empty vector and k larger than size."
        },
        {
            "Q069",
            "Arrays",
            "Easy",
            "Two sum",
            "Implement the stated behavior and document edge cases.",
            "nested pairs",
            "std::optional<std::pair<int,int>> two_sum(const std::vector<int>& values, int target)",
            "2 7 11 15; 9",
            "indices 0 1",
            "Return indices and define duplicate handling."
        },
        {
            "Q070",
            "Arrays",
            "Easy",
            "Two sum",
            "Implement the stated behavior and document edge cases.",
            "hash complement lookup",
            "std::optional<std::pair<int,int>> two_sum(const std::vector<int>& values, int target)",
            "2 7 11 15; 9",
            "indices 0 1",
            "Return indices and define duplicate handling."
        },
        {
            "Q071",
            "Arrays",
            "Medium",
            "Maximum subarray",
            "Implement the stated behavior and document edge cases.",
            "enumerate all ranges",
            "long long max_subarray(const std::vector<int>& values)",
            "-2 1 -3 4 -1 2 1 -5 4",
            "6",
            "Support all-negative input."
        },
        {
            "Q072",
            "Arrays",
            "Medium",
            "Maximum subarray",
            "Implement the stated behavior and document edge cases.",
            "Kadane state",
            "long long max_subarray(const std::vector<int>& values)",
            "-2 1 -3 4 -1 2 1 -5 4",
            "6",
            "Support all-negative input."
        },
        {
            "Q073",
            "Arrays",
            "Medium",
            "Product except self",
            "Implement the stated behavior and document edge cases.",
            "prefix and suffix arrays",
            "std::vector<long long> products(const std::vector<int>& values)",
            "1 2 3 4",
            "24 12 8 6",
            "Do not divide by elements."
        },
        {
            "Q074",
            "Arrays",
            "Medium",
            "Product except self",
            "Implement the stated behavior and document edge cases.",
            "one result buffer with two passes",
            "std::vector<long long> products(const std::vector<int>& values)",
            "1 2 3 4",
            "24 12 8 6",
            "Do not divide by elements."
        },
        {
            "Q075",
            "Arrays",
            "Easy",
            "Merge sorted vectors",
            "Implement the stated behavior and document edge cases.",
            "append then sort",
            "std::vector<int> merge_sorted(const std::vector<int>& a, const std::vector<int>& b)",
            "1 3 5; 2 4 6",
            "1 2 3 4 5 6",
            "Keep O(n+m) time."
        },
        {
            "Q076",
            "Arrays",
            "Easy",
            "Merge sorted vectors",
            "Implement the stated behavior and document edge cases.",
            "two pointers",
            "std::vector<int> merge_sorted(const std::vector<int>& a, const std::vector<int>& b)",
            "1 3 5; 2 4 6",
            "1 2 3 4 5 6",
            "Keep O(n+m) time."
        },
        {
            "Q077",
            "Arrays",
            "Medium",
            "Majority element",
            "Implement the stated behavior and document edge cases.",
            "frequency map",
            "std::optional<int> majority(const std::vector<int>& values)",
            "2 2 1 2 3 2 2",
            "2",
            "Verify candidate occurs more than n/2 times."
        },
        {
            "Q078",
            "Arrays",
            "Medium",
            "Majority element",
            "Implement the stated behavior and document edge cases.",
            "Boyer-Moore vote then verify",
            "std::optional<int> majority(const std::vector<int>& values)",
            "2 2 1 2 3 2 2",
            "2",
            "Verify candidate occurs more than n/2 times."
        },
        {
            "Q079",
            "Arrays",
            "Easy",
            "Longest increasing run",
            "Implement the stated behavior and document edge cases.",
            "compare every subrange",
            "std::size_t increasing_run(const std::vector<int>& values)",
            "1 2 3 2 4 5",
            "3",
            "Run is contiguous."
        },
        {
            "Q080",
            "Arrays",
            "Easy",
            "Longest increasing run",
            "Implement the stated behavior and document edge cases.",
            "single forward scan",
            "std::size_t increasing_run(const std::vector<int>& values)",
            "1 2 3 2 4 5",
            "3",
            "Run is contiguous."
        },
        {
            "Q081",
            "Arrays",
            "Easy",
            "Missing number",
            "Implement the stated behavior and document edge cases.",
            "sort and locate gap",
            "int missing_number(const std::vector<int>& values)",
            "3 0 1",
            "2",
            "Input holds unique values from [0,n]."
        },
        {
            "Q082",
            "Arrays",
            "Easy",
            "Missing number",
            "Implement the stated behavior and document edge cases.",
            "XOR or arithmetic sum",
            "int missing_number(const std::vector<int>& values)",
            "3 0 1",
            "2",
            "Input holds unique values from [0,n]."
        },
        {
            "Q083",
            "Arrays",
            "Easy",
            "Matrix transpose",
            "Implement the stated behavior and document edge cases.",
            "nested copy loops",
            "Matrix transpose(const Matrix& matrix)",
            "1 2 / 3 4",
            "1 3 / 2 4",
            "Validate rectangular dimensions."
        },
        {
            "Q084",
            "Arrays",
            "Easy",
            "Matrix transpose",
            "Implement the stated behavior and document edge cases.",
            "allocate output by dimensions",
            "Matrix transpose(const Matrix& matrix)",
            "1 2 / 3 4",
            "1 3 / 2 4",
            "Validate rectangular dimensions."
        },
        {
            "Q085",
            "Arrays",
            "Medium",
            "Spiral matrix",
            "Implement the stated behavior and document edge cases.",
            "visited-direction walk",
            "std::vector<int> spiral(const Matrix& matrix)",
            "1 2 3 / 4 5 6",
            "1 2 3 6 5 4",
            "Support one-row and one-column matrices."
        },
        {
            "Q086",
            "Arrays",
            "Medium",
            "Spiral matrix",
            "Implement the stated behavior and document edge cases.",
            "four shrinking boundaries",
            "std::vector<int> spiral(const Matrix& matrix)",
            "1 2 3 / 4 5 6",
            "1 2 3 6 5 4",
            "Support one-row and one-column matrices."
        },
        {
            "Q087",
            "Arrays",
            "Easy",
            "Set intersection",
            "Implement the stated behavior and document edge cases.",
            "frequency map",
            "std::vector<int> intersect(const std::vector<int>& a, const std::vector<int>& b)",
            "1 2 2 3; 2 2 4",
            "2 2",
            "Define whether duplicate multiplicity is preserved."
        },
        {
            "Q088",
            "Arrays",
            "Easy",
            "Set intersection",
            "Implement the stated behavior and document edge cases.",
            "sort and two pointers",
            "std::vector<int> intersect(const std::vector<int>& a, const std::vector<int>& b)",
            "1 2 2 3; 2 2 4",
            "2 2",
            "Define whether duplicate multiplicity is preserved."
        },
        {
            "Q089",
            "Arrays",
            "Easy",
            "Best stock trade",
            "Implement the stated behavior and document edge cases.",
            "try every pair",
            "int max_profit(const std::vector<int>& prices)",
            "7 1 5 3 6 4",
            "5",
            "One buy then one later sell."
        },
        {
            "Q090",
            "Arrays",
            "Easy",
            "Best stock trade",
            "Implement the stated behavior and document edge cases.",
            "track minimum prefix price",
            "int max_profit(const std::vector<int>& prices)",
            "7 1 5 3 6 4",
            "5",
            "One buy then one later sell."
        },
        {
            "Q091",
            "Arrays",
            "Medium",
            "Equilibrium index",
            "Implement the stated behavior and document edge cases.",
            "sum both sides each index",
            "std::optional<std::size_t> equilibrium(const std::vector<int>& values)",
            "1 3 5 2 2",
            "2",
            "Use zero-based indexing and define first match."
        },
        {
            "Q092",
            "Arrays",
            "Medium",
            "Equilibrium index",
            "Implement the stated behavior and document edge cases.",
            "total sum and rolling left sum",
            "std::optional<std::size_t> equilibrium(const std::vector<int>& values)",
            "1 3 5 2 2",
            "2",
            "Use zero-based indexing and define first match."
        },
        {
            "Q093",
            "Sorting",
            "Easy",
            "Bubble sort",
            "Implement the stated behavior and document edge cases.",
            "basic adjacent passes",
            "void bubble_sort(std::vector<int>& values)",
            "5 1 4 2 8",
            "1 2 4 5 8",
            "Stop early when a pass makes no swap."
        },
        {
            "Q094",
            "Sorting",
            "Easy",
            "Bubble sort",
            "Implement the stated behavior and document edge cases.",
            "optimized shrinking boundary",
            "void bubble_sort(std::vector<int>& values)",
            "5 1 4 2 8",
            "1 2 4 5 8",
            "Stop early when a pass makes no swap."
        },
        {
            "Q095",
            "Sorting",
            "Easy",
            "Insertion sort",
            "Implement the stated behavior and document edge cases.",
            "shift larger items",
            "void insertion_sort(std::vector<int>& values)",
            "9 5 1 4 3",
            "1 3 4 5 9",
            "Preserve stability."
        },
        {
            "Q096",
            "Sorting",
            "Easy",
            "Insertion sort",
            "Implement the stated behavior and document edge cases.",
            "binary-search insertion position",
            "void insertion_sort(std::vector<int>& values)",
            "9 5 1 4 3",
            "1 3 4 5 9",
            "Preserve stability."
        },
        {
            "Q097",
            "Sorting",
            "Easy",
            "Selection sort",
            "Implement the stated behavior and document edge cases.",
            "minimum selection",
            "void selection_sort(std::vector<int>& values)",
            "64 25 12 22 11",
            "11 12 22 25 64",
            "Count swaps and comparisons."
        },
        {
            "Q098",
            "Sorting",
            "Easy",
            "Selection sort",
            "Implement the stated behavior and document edge cases.",
            "maximum selection from the end",
            "void selection_sort(std::vector<int>& values)",
            "64 25 12 22 11",
            "11 12 22 25 64",
            "Count swaps and comparisons."
        },
        {
            "Q099",
            "Sorting",
            "Medium",
            "Merge sort",
            "Implement the stated behavior and document edge cases.",
            "recursive split and merge",
            "void merge_sort(std::vector<int>& values)",
            "38 27 43 3 9 82 10",
            "3 9 10 27 38 43 82",
            "State auxiliary memory use."
        },
        {
            "Q100",
            "Sorting",
            "Medium",
            "Merge sort",
            "Implement the stated behavior and document edge cases.",
            "bottom-up width-doubling merge",
            "void merge_sort(std::vector<int>& values)",
            "38 27 43 3 9 82 10",
            "3 9 10 27 38 43 82",
            "State auxiliary memory use."
        },
        {
            "Q101",
            "Sorting",
            "Medium",
            "Quick sort",
            "Implement the stated behavior and document edge cases.",
            "Lomuto partition",
            "void quick_sort(std::vector<int>& values)",
            "10 7 8 9 1 5",
            "1 5 7 8 9 10",
            "Discuss worst-case input."
        },
        {
            "Q102",
            "Sorting",
            "Medium",
            "Quick sort",
            "Implement the stated behavior and document edge cases.",
            "Hoare partition",
            "void quick_sort(std::vector<int>& values)",
            "10 7 8 9 1 5",
            "1 5 7 8 9 10",
            "Discuss worst-case input."
        },
        {
            "Q103",
            "Sorting",
            "Medium",
            "Dutch flag",
            "Implement the stated behavior and document edge cases.",
            "count each color",
            "void sort_colors(std::vector<int>& values)",
            "2 0 2 1 1 0",
            "0 0 1 1 2 2",
            "Reject values outside 0, 1, and 2."
        },
        {
            "Q104",
            "Sorting",
            "Medium",
            "Dutch flag",
            "Implement the stated behavior and document edge cases.",
            "three pointers in one pass",
            "void sort_colors(std::vector<int>& values)",
            "2 0 2 1 1 0",
            "0 0 1 1 2 2",
            "Reject values outside 0, 1, and 2."
        },
        {
            "Q105",
            "Sorting",
            "Medium",
            "K largest values",
            "Implement the stated behavior and document edge cases.",
            "sort full vector",
            "std::vector<int> k_largest(std::vector<int> values, std::size_t k)",
            "3 2 1 5 6 4; k=2",
            "6 5",
            "Specify output ordering."
        },
        {
            "Q106",
            "Sorting",
            "Medium",
            "K largest values",
            "Implement the stated behavior and document edge cases.",
            "size-k min heap",
            "std::vector<int> k_largest(std::vector<int> values, std::size_t k)",
            "3 2 1 5 6 4; k=2",
            "6 5",
            "Specify output ordering."
        },
        {
            "Q107",
            "Sorting",
            "Hard",
            "Merge k sorted lists",
            "Implement the stated behavior and document edge cases.",
            "concatenate then sort",
            "std::vector<int> merge_k(const std::vector<std::vector<int>>& lists)",
            "[1,4],[2,5],[3,6]",
            "1 2 3 4 5 6",
            "Handle empty lists."
        },
        {
            "Q108",
            "Sorting",
            "Hard",
            "Merge k sorted lists",
            "Implement the stated behavior and document edge cases.",
            "min heap of current heads",
            "std::vector<int> merge_k(const std::vector<std::vector<int>>& lists)",
            "[1,4],[2,5],[3,6]",
            "1 2 3 4 5 6",
            "Handle empty lists."
        },
        {
            "Q109",
            "Searching",
            "Easy",
            "Binary search",
            "Implement the stated behavior and document edge cases.",
            "recursive range",
            "std::optional<std::size_t> binary_search(const std::vector<int>& values, int target)",
            "1 3 5 7 9; 7",
            "3",
            "Input is sorted; avoid midpoint overflow."
        },
        {
            "Q110",
            "Searching",
            "Easy",
            "Binary search",
            "Implement the stated behavior and document edge cases.",
            "iterative half-open interval",
            "std::optional<std::size_t> binary_search(const std::vector<int>& values, int target)",
            "1 3 5 7 9; 7",
            "3",
            "Input is sorted; avoid midpoint overflow."
        },
        {
            "Q111",
            "Searching",
            "Easy",
            "First occurrence",
            "Implement the stated behavior and document edge cases.",
            "linear scan",
            "std::optional<std::size_t> first_index(const std::vector<int>& values, int target)",
            "1 2 2 2 5; 2",
            "1",
            "Return the earliest matching index."
        },
        {
            "Q112",
            "Searching",
            "Easy",
            "First occurrence",
            "Implement the stated behavior and document edge cases.",
            "lower bound",
            "std::optional<std::size_t> first_index(const std::vector<int>& values, int target)",
            "1 2 2 2 5; 2",
            "1",
            "Return the earliest matching index."
        },
        {
            "Q113",
            "Searching",
            "Easy",
            "Last occurrence",
            "Implement the stated behavior and document edge cases.",
            "linear scan from right",
            "std::optional<std::size_t> last_index(const std::vector<int>& values, int target)",
            "1 2 2 2 5; 2",
            "3",
            "Return empty if target is absent."
        },
        {
            "Q114",
            "Searching",
            "Easy",
            "Last occurrence",
            "Implement the stated behavior and document edge cases.",
            "upper bound minus one",
            "std::optional<std::size_t> last_index(const std::vector<int>& values, int target)",
            "1 2 2 2 5; 2",
            "3",
            "Return empty if target is absent."
        },
        {
            "Q115",
            "Searching",
            "Medium",
            "Search rotated array",
            "Implement the stated behavior and document edge cases.",
            "find pivot then binary search",
            "std::optional<std::size_t> rotated_search(const std::vector<int>& values, int target)",
            "4 5 6 7 0 1 2; 0",
            "4",
            "Assume distinct values."
        },
        {
            "Q116",
            "Searching",
            "Medium",
            "Search rotated array",
            "Implement the stated behavior and document edge cases.",
            "one-pass modified binary search",
            "std::optional<std::size_t> rotated_search(const std::vector<int>& values, int target)",
            "4 5 6 7 0 1 2; 0",
            "4",
            "Assume distinct values."
        },
        {
            "Q117",
            "Searching",
            "Easy",
            "Integer square root",
            "Implement the stated behavior and document edge cases.",
            "increment until next square exceeds n",
            "int floor_sqrt(int value)",
            "27",
            "5",
            "Do not overflow when squaring."
        },
        {
            "Q118",
            "Searching",
            "Easy",
            "Integer square root",
            "Implement the stated behavior and document edge cases.",
            "binary search using division",
            "int floor_sqrt(int value)",
            "27",
            "5",
            "Do not overflow when squaring."
        },
        {
            "Q119",
            "Searching",
            "Medium",
            "Peak element",
            "Implement the stated behavior and document edge cases.",
            "scan neighbors",
            "std::size_t peak_index(const std::vector<int>& values)",
            "1 2 3 1",
            "2",
            "Assume adjacent values differ."
        },
        {
            "Q120",
            "Searching",
            "Medium",
            "Peak element",
            "Implement the stated behavior and document edge cases.",
            "binary slope search",
            "std::size_t peak_index(const std::vector<int>& values)",
            "1 2 3 1",
            "2",
            "Assume adjacent values differ."
        },
        {
            "Q121",
            "Recursion",
            "Easy",
            "Power",
            "Implement the stated behavior and document edge cases.",
            "linear recursive multiplication",
            "long long power(long long base, unsigned exponent)",
            "2 10",
            "1024",
            "Compare O(n) and O(log n) methods."
        },
        {
            "Q122",
            "Recursion",
            "Easy",
            "Power",
            "Implement the stated behavior and document edge cases.",
            "exponentiation by squaring",
            "long long power(long long base, unsigned exponent)",
            "2 10",
            "1024",
            "Compare O(n) and O(log n) methods."
        },
        {
            "Q123",
            "Recursion",
            "Medium",
            "Generate subsets",
            "Implement the stated behavior and document edge cases.",
            "include/exclude recursion",
            "std::vector<std::vector<int>> subsets(const std::vector<int>& values)",
            "1 2",
            "[],[1],[2],[1,2]",
            "Include the empty subset."
        },
        {
            "Q124",
            "Recursion",
            "Medium",
            "Generate subsets",
            "Implement the stated behavior and document edge cases.",
            "iterative doubling",
            "std::vector<std::vector<int>> subsets(const std::vector<int>& values)",
            "1 2",
            "[],[1],[2],[1,2]",
            "Include the empty subset."
        },
        {
            "Q125",
            "Recursion",
            "Medium",
            "Unique permutations",
            "Implement the stated behavior and document edge cases.",
            "sort and next_permutation",
            "std::vector<std::string> permutations(std::string text)",
            "aab",
            "aab,aba,baa",
            "Avoid duplicate outputs."
        },
        {
            "Q126",
            "Recursion",
            "Medium",
            "Unique permutations",
            "Implement the stated behavior and document edge cases.",
            "backtracking with per-depth set",
            "std::vector<std::string> permutations(std::string text)",
            "aab",
            "aab,aba,baa",
            "Avoid duplicate outputs."
        },
        {
            "Q127",
            "Recursion",
            "Medium",
            "Combinations",
            "Implement the stated behavior and document edge cases.",
            "enumerate bit masks",
            "std::vector<std::vector<int>> choose(int n, int k)",
            "n=4 k=2",
            "[1,2] ... [3,4]",
            "Prune branches with too few remaining values."
        },
        {
            "Q128",
            "Recursion",
            "Medium",
            "Combinations",
            "Implement the stated behavior and document edge cases.",
            "backtracking by start index",
            "std::vector<std::vector<int>> choose(int n, int k)",
            "n=4 k=2",
            "[1,2] ... [3,4]",
            "Prune branches with too few remaining values."
        },
        {
            "Q129",
            "Recursion",
            "Medium",
            "Balanced parentheses",
            "Implement the stated behavior and document edge cases.",
            "generate then validate",
            "std::vector<std::string> parentheses(unsigned pairs)",
            "3",
            "((())),(()()),(())(),...",
            "Never allow a prefix with more closers than openers."
        },
        {
            "Q130",
            "Recursion",
            "Medium",
            "Balanced parentheses",
            "Implement the stated behavior and document edge cases.",
            "constrained backtracking",
            "std::vector<std::string> parentheses(unsigned pairs)",
            "3",
            "((())),(()()),(())(),...",
            "Never allow a prefix with more closers than openers."
        },
        {
            "Q131",
            "Recursion",
            "Medium",
            "Maze paths",
            "Implement the stated behavior and document edge cases.",
            "enumerate paths with visited set",
            "std::vector<std::string> paths(const Grid& grid)",
            "2x2 open grid",
            "DR,RD",
            "Prevent revisiting cells."
        },
        {
            "Q132",
            "Recursion",
            "Medium",
            "Maze paths",
            "Implement the stated behavior and document edge cases.",
            "backtracking with restore",
            "std::vector<std::string> paths(const Grid& grid)",
            "2x2 open grid",
            "DR,RD",
            "Prevent revisiting cells."
        },
        {
            "Q133",
            "Recursion",
            "Hard",
            "N queens",
            "Implement the stated behavior and document edge cases.",
            "check board cells",
            "std::vector<Board> solve_queens(unsigned n)",
            "4",
            "2 solutions",
            "No two queens share row, column, or diagonal."
        },
        {
            "Q134",
            "Recursion",
            "Hard",
            "N queens",
            "Implement the stated behavior and document edge cases.",
            "column and diagonal occupancy sets",
            "std::vector<Board> solve_queens(unsigned n)",
            "4",
            "2 solutions",
            "No two queens share row, column, or diagonal."
        },
        {
            "Q135",
            "Recursion",
            "Easy",
            "Tower of Hanoi",
            "Implement the stated behavior and document edge cases.",
            "recursive decomposition",
            "std::vector<Move> hanoi(unsigned disks)",
            "3",
            "7 moves",
            "Move only one disk and never put a larger disk on a smaller one."
        },
        {
            "Q136",
            "Recursion",
            "Easy",
            "Tower of Hanoi",
            "Implement the stated behavior and document edge cases.",
            "explicit move-stack simulation",
            "std::vector<Move> hanoi(unsigned disks)",
            "3",
            "7 moves",
            "Move only one disk and never put a larger disk on a smaller one."
        },
        {
            "Q137",
            "StackQueue",
            "Easy",
            "Balanced brackets",
            "Implement the stated behavior and document edge cases.",
            "stack expected closing tokens",
            "bool valid_brackets(std::string_view text)",
            "([]{})",
            "true",
            "Test premature closing and mixed types."
        },
        {
            "Q138",
            "StackQueue",
            "Easy",
            "Balanced brackets",
            "Implement the stated behavior and document edge cases.",
            "stack opening tokens with matching lookup",
            "bool valid_brackets(std::string_view text)",
            "([]{})",
            "true",
            "Test premature closing and mixed types."
        },
        {
            "Q139",
            "StackQueue",
            "Medium",
            "Queue using stacks",
            "Implement the stated behavior and document edge cases.",
            "transfer on every pop",
            "class QueueFromStacks",
            "push 1 2; pop",
            "1",
            "Each element should move only amortized once."
        },
        {
            "Q140",
            "StackQueue",
            "Medium",
            "Queue using stacks",
            "Implement the stated behavior and document edge cases.",
            "lazy transfer when output stack empties",
            "class QueueFromStacks",
            "push 1 2; pop",
            "1",
            "Each element should move only amortized once."
        },
        {
            "Q141",
            "StackQueue",
            "Medium",
            "Min stack",
            "Implement the stated behavior and document edge cases.",
            "store pair(value,min-so-far)",
            "class MinStack",
            "push 5 2 8; min",
            "2",
            "All operations should be O(1)."
        },
        {
            "Q142",
            "StackQueue",
            "Medium",
            "Min stack",
            "Implement the stated behavior and document edge cases.",
            "store only minimum changes",
            "class MinStack",
            "push 5 2 8; min",
            "2",
            "All operations should be O(1)."
        },
        {
            "Q143",
            "StackQueue",
            "Medium",
            "Next greater element",
            "Implement the stated behavior and document edge cases.",
            "scan right for each position",
            "std::vector<int> next_greater(const std::vector<int>& values)",
            "4 5 2 25",
            "5 25 25 -1",
            "Use -1 when no greater element exists."
        },
        {
            "Q144",
            "StackQueue",
            "Medium",
            "Next greater element",
            "Implement the stated behavior and document edge cases.",
            "monotonic stack",
            "std::vector<int> next_greater(const std::vector<int>& values)",
            "4 5 2 25",
            "5 25 25 -1",
            "Use -1 when no greater element exists."
        },
        {
            "Q145",
            "StackQueue",
            "Hard",
            "Sliding maximum",
            "Implement the stated behavior and document edge cases.",
            "multiset window",
            "std::vector<int> window_max(const std::vector<int>& values, std::size_t k)",
            "1 3 -1 -3 5 3 6 7; k=3",
            "3 3 5 5 6 7",
            "Reject k=0 and handle k>n."
        },
        {
            "Q146",
            "StackQueue",
            "Hard",
            "Sliding maximum",
            "Implement the stated behavior and document edge cases.",
            "monotonic deque",
            "std::vector<int> window_max(const std::vector<int>& values, std::size_t k)",
            "1 3 -1 -3 5 3 6 7; k=3",
            "3 3 5 5 6 7",
            "Reject k=0 and handle k>n."
        },
        {
            "Q147",
            "StackQueue",
            "Medium",
            "Postfix evaluation",
            "Implement the stated behavior and document edge cases.",
            "tokenize with operand stack",
            "std::optional<long long> eval_postfix(std::string_view expression)",
            "2 3 4 * +",
            "14",
            "Reject missing operands and division by zero."
        },
        {
            "Q148",
            "StackQueue",
            "Medium",
            "Postfix evaluation",
            "Implement the stated behavior and document edge cases.",
            "parse tokens and apply operator table",
            "std::optional<long long> eval_postfix(std::string_view expression)",
            "2 3 4 * +",
            "14",
            "Reject missing operands and division by zero."
        },
        {
            "Q149",
            "ListsTrees",
            "Easy",
            "Reverse linked list",
            "Implement the stated behavior and document edge cases.",
            "iterative pointer reversal",
            "Node* reverse(Node* head)",
            "1->2->3",
            "3->2->1",
            "Preserve ownership and terminate final next pointer."
        },
        {
            "Q150",
            "ListsTrees",
            "Easy",
            "Reverse linked list",
            "Implement the stated behavior and document edge cases.",
            "recursive head-tail return",
            "Node* reverse(Node* head)",
            "1->2->3",
            "3->2->1",
            "Preserve ownership and terminate final next pointer."
        },
        {
            "Q151",
            "ListsTrees",
            "Easy",
            "Detect list cycle",
            "Implement the stated behavior and document edge cases.",
            "visited address set",
            "bool has_cycle(const Node* head)",
            "1->2->3->2",
            "true",
            "Do not mutate list nodes."
        },
        {
            "Q152",
            "ListsTrees",
            "Easy",
            "Detect list cycle",
            "Implement the stated behavior and document edge cases.",
            "Floyd slow-fast pointers",
            "bool has_cycle(const Node* head)",
            "1->2->3->2",
            "true",
            "Do not mutate list nodes."
        },
        {
            "Q153",
            "ListsTrees",
            "Easy",
            "Middle list node",
            "Implement the stated behavior and document edge cases.",
            "count then advance halfway",
            "Node* middle(Node* head)",
            "1->2->3->4->5",
            "3",
            "Define which middle is returned for even length."
        },
        {
            "Q154",
            "ListsTrees",
            "Easy",
            "Middle list node",
            "Implement the stated behavior and document edge cases.",
            "slow-fast pointers",
            "Node* middle(Node* head)",
            "1->2->3->4->5",
            "3",
            "Define which middle is returned for even length."
        },
        {
            "Q155",
            "ListsTrees",
            "Medium",
            "BST insertion and lookup",
            "Implement the stated behavior and document edge cases.",
            "recursive operations",
            "class BinarySearchTree",
            "insert 8,3,10; find 3",
            "true",
            "Specify duplicate-key behavior."
        },
        {
            "Q156",
            "ListsTrees",
            "Medium",
            "BST insertion and lookup",
            "Implement the stated behavior and document edge cases.",
            "iterative operations",
            "class BinarySearchTree",
            "insert 8,3,10; find 3",
            "true",
            "Specify duplicate-key behavior."
        },
        {
            "Q157",
            "ListsTrees",
            "Medium",
            "Validate BST",
            "Implement the stated behavior and document edge cases.",
            "inorder monotonicity",
            "bool valid_bst(const Node* root)",
            "root 5; left 1; right 7",
            "true",
            "Check full ancestor bounds, not only parent values."
        },
        {
            "Q158",
            "ListsTrees",
            "Medium",
            "Validate BST",
            "Implement the stated behavior and document edge cases.",
            "propagate lower and upper bounds",
            "bool valid_bst(const Node* root)",
            "root 5; left 1; right 7",
            "true",
            "Check full ancestor bounds, not only parent values."
        },
        {
            "Q159",
            "ListsTrees",
            "Easy",
            "Tree level order",
            "Implement the stated behavior and document edge cases.",
            "queue by level width",
            "std::vector<std::vector<int>> levels(const Node* root)",
            "1 / 2 3 / 4 5",
            "[[1],[2,3],[4,5]]",
            "Return empty for a null root."
        },
        {
            "Q160",
            "ListsTrees",
            "Easy",
            "Tree level order",
            "Implement the stated behavior and document edge cases.",
            "queue with depth labels",
            "std::vector<std::vector<int>> levels(const Node* root)",
            "1 / 2 3 / 4 5",
            "[[1],[2,3],[4,5]]",
            "Return empty for a null root."
        },
        {
            "Q161",
            "ListsTrees",
            "Medium",
            "Lowest common ancestor",
            "Implement the stated behavior and document edge cases.",
            "search paths for each target",
            "const Node* lca(const Node* root, int a, int b)",
            "BST nodes 2 and 8 under 5",
            "5",
            "Handle missing nodes explicitly."
        },
        {
            "Q162",
            "ListsTrees",
            "Medium",
            "Lowest common ancestor",
            "Implement the stated behavior and document edge cases.",
            "single BST descent",
            "const Node* lca(const Node* root, int a, int b)",
            "BST nodes 2 and 8 under 5",
            "5",
            "Handle missing nodes explicitly."
        },
        {
            "Q163",
            "ListsTrees",
            "Medium",
            "Tree diameter",
            "Implement the stated behavior and document edge cases.",
            "height helper at every node",
            "int diameter(const Node* root)",
            "balanced 5-node tree",
            "3 edges",
            "Return edge count."
        },
        {
            "Q164",
            "ListsTrees",
            "Medium",
            "Tree diameter",
            "Implement the stated behavior and document edge cases.",
            "one postorder traversal",
            "int diameter(const Node* root)",
            "balanced 5-node tree",
            "3 edges",
            "Return edge count."
        },
        {
            "Q165",
            "Graphs",
            "Easy",
            "Breadth-first traversal",
            "Implement the stated behavior and document edge cases.",
            "queue and visited vector",
            "std::vector<int> bfs(const Graph& graph, int start)",
            "0:{1,2}; 1:{3}",
            "0 1 2 3",
            "Mark visited when enqueuing."
        },
        {
            "Q166",
            "Graphs",
            "Easy",
            "Breadth-first traversal",
            "Implement the stated behavior and document edge cases.",
            "queue and distance array",
            "std::vector<int> bfs(const Graph& graph, int start)",
            "0:{1,2}; 1:{3}",
            "0 1 2 3",
            "Mark visited when enqueuing."
        },
        {
            "Q167",
            "Graphs",
            "Easy",
            "Depth-first traversal",
            "Implement the stated behavior and document edge cases.",
            "recursive DFS",
            "std::vector<int> dfs(const Graph& graph, int start)",
            "0:{1,2}; 1:{3}",
            "0 1 3 2",
            "Avoid revisiting vertices in cycles."
        },
        {
            "Q168",
            "Graphs",
            "Easy",
            "Depth-first traversal",
            "Implement the stated behavior and document edge cases.",
            "explicit stack",
            "std::vector<int> dfs(const Graph& graph, int start)",
            "0:{1,2}; 1:{3}",
            "0 1 3 2",
            "Avoid revisiting vertices in cycles."
        },
        {
            "Q169",
            "Graphs",
            "Medium",
            "Cycle in undirected graph",
            "Implement the stated behavior and document edge cases.",
            "DFS parent tracking",
            "bool has_cycle(const Graph& graph)",
            "triangle edges",
            "true",
            "Account for parent edge."
        },
        {
            "Q170",
            "Graphs",
            "Medium",
            "Cycle in undirected graph",
            "Implement the stated behavior and document edge cases.",
            "disjoint-set union",
            "bool has_cycle(const Graph& graph)",
            "triangle edges",
            "true",
            "Account for parent edge."
        },
        {
            "Q171",
            "Graphs",
            "Medium",
            "Topological order",
            "Implement the stated behavior and document edge cases.",
            "DFS color states",
            "std::vector<int> topo_sort(const Graph& dag)",
            "0->2,1->2",
            "0 1 2",
            "Report a cycle rather than partial order."
        },
        {
            "Q172",
            "Graphs",
            "Medium",
            "Topological order",
            "Implement the stated behavior and document edge cases.",
            "Kahn indegree queue",
            "std::vector<int> topo_sort(const Graph& dag)",
            "0->2,1->2",
            "0 1 2",
            "Report a cycle rather than partial order."
        },
        {
            "Q173",
            "Graphs",
            "Medium",
            "Shortest unweighted path",
            "Implement the stated behavior and document edge cases.",
            "BFS predecessor array",
            "std::vector<int> shortest_path(const Graph& graph, int s, int t)",
            "0-1-3; 0-2-3",
            "0 1 3",
            "Return empty when unreachable."
        },
        {
            "Q174",
            "Graphs",
            "Medium",
            "Shortest unweighted path",
            "Implement the stated behavior and document edge cases.",
            "bidirectional BFS",
            "std::vector<int> shortest_path(const Graph& graph, int s, int t)",
            "0-1-3; 0-2-3",
            "0 1 3",
            "Return empty when unreachable."
        },
        {
            "Q175",
            "Graphs",
            "Medium",
            "Dijkstra shortest paths",
            "Implement the stated behavior and document edge cases.",
            "O(V^2) scan",
            "std::vector<long long> dijkstra(const WeightedGraph& graph, int source)",
            "0-1:4, 0-2:1, 2-1:2",
            "0 3 1",
            "Reject negative edge weights."
        },
        {
            "Q176",
            "Graphs",
            "Medium",
            "Dijkstra shortest paths",
            "Implement the stated behavior and document edge cases.",
            "priority queue with stale-entry check",
            "std::vector<long long> dijkstra(const WeightedGraph& graph, int source)",
            "0-1:4, 0-2:1, 2-1:2",
            "0 3 1",
            "Reject negative edge weights."
        },
        {
            "Q177",
            "Graphs",
            "Medium",
            "Minimum spanning tree",
            "Implement the stated behavior and document edge cases.",
            "Prim with adjacency matrix",
            "long long mst_weight(int n, std::vector<Edge> edges)",
            "edges 0-1:1,1-2:2,0-2:5",
            "3",
            "Report disconnected graph."
        },
        {
            "Q178",
            "Graphs",
            "Medium",
            "Minimum spanning tree",
            "Implement the stated behavior and document edge cases.",
            "Kruskal with disjoint set",
            "long long mst_weight(int n, std::vector<Edge> edges)",
            "edges 0-1:1,1-2:2,0-2:5",
            "3",
            "Report disconnected graph."
        },
        {
            "Q179",
            "DynamicProgramming",
            "Easy",
            "Climb stairs",
            "Implement the stated behavior and document edge cases.",
            "memoized recursion",
            "long long ways(unsigned n)",
            "5",
            "8",
            "Take one or two steps."
        },
        {
            "Q180",
            "DynamicProgramming",
            "Easy",
            "Climb stairs",
            "Implement the stated behavior and document edge cases.",
            "rolling tabulation",
            "long long ways(unsigned n)",
            "5",
            "8",
            "Take one or two steps."
        },
        {
            "Q181",
            "DynamicProgramming",
            "Medium",
            "Minimum coins",
            "Implement the stated behavior and document edge cases.",
            "top-down memoization",
            "int min_coins(const std::vector<int>& coins, int amount)",
            "1 3 4; amount=6",
            "2",
            "Return -1 when impossible."
        },
        {
            "Q182",
            "DynamicProgramming",
            "Medium",
            "Minimum coins",
            "Implement the stated behavior and document edge cases.",
            "bottom-up tabulation",
            "int min_coins(const std::vector<int>& coins, int amount)",
            "1 3 4; amount=6",
            "2",
            "Return -1 when impossible."
        },
        {
            "Q183",
            "DynamicProgramming",
            "Medium",
            "Coin combinations",
            "Implement the stated behavior and document edge cases.",
            "recursive choose-or-skip",
            "long long combinations(const std::vector<int>& coins, int amount)",
            "1 2 5; amount=5",
            "4",
            "Order of coins must not create duplicate combinations."
        },
        {
            "Q184",
            "DynamicProgramming",
            "Medium",
            "Coin combinations",
            "Implement the stated behavior and document edge cases.",
            "one-dimensional table by coin",
            "long long combinations(const std::vector<int>& coins, int amount)",
            "1 2 5; amount=5",
            "4",
            "Order of coins must not create duplicate combinations."
        },
        {
            "Q185",
            "DynamicProgramming",
            "Medium",
            "Longest common subsequence",
            "Implement the stated behavior and document edge cases.",
            "recursive memo table",
            "int lcs(std::string_view a, std::string_view b)",
            "abcde ace",
            "3",
            "Subsequence need not be contiguous."
        },
        {
            "Q186",
            "DynamicProgramming",
            "Medium",
            "Longest common subsequence",
            "Implement the stated behavior and document edge cases.",
            "rolling-row tabulation",
            "int lcs(std::string_view a, std::string_view b)",
            "abcde ace",
            "3",
            "Subsequence need not be contiguous."
        },
        {
            "Q187",
            "DynamicProgramming",
            "Medium",
            "Edit distance",
            "Implement the stated behavior and document edge cases.",
            "memoized recursion",
            "int edit_distance(std::string_view a, std::string_view b)",
            "horse ros",
            "3",
            "Insertion, deletion, and replacement each cost one."
        },
        {
            "Q188",
            "DynamicProgramming",
            "Medium",
            "Edit distance",
            "Implement the stated behavior and document edge cases.",
            "tabulation with two rows",
            "int edit_distance(std::string_view a, std::string_view b)",
            "horse ros",
            "3",
            "Insertion, deletion, and replacement each cost one."
        },
        {
            "Q189",
            "DynamicProgramming",
            "Medium",
            "Longest increasing subsequence",
            "Implement the stated behavior and document edge cases.",
            "O(n^2) DP",
            "int lis(const std::vector<int>& values)",
            "10 9 2 5 3 7 101 18",
            "4",
            "Subsequence is not required to be contiguous."
        },
        {
            "Q190",
            "DynamicProgramming",
            "Medium",
            "Longest increasing subsequence",
            "Implement the stated behavior and document edge cases.",
            "tails with lower_bound",
            "int lis(const std::vector<int>& values)",
            "10 9 2 5 3 7 101 18",
            "4",
            "Subsequence is not required to be contiguous."
        },
        {
            "Q191",
            "DynamicProgramming",
            "Medium",
            "0/1 knapsack",
            "Implement the stated behavior and document edge cases.",
            "2D item-capacity table",
            "int knapsack(const Items& items, int capacity)",
            "weights 1,3,4; values 15,20,30; cap 4",
            "35",
            "Each item can be selected at most once."
        },
        {
            "Q192",
            "DynamicProgramming",
            "Medium",
            "0/1 knapsack",
            "Implement the stated behavior and document edge cases.",
            "1D descending-capacity state",
            "int knapsack(const Items& items, int capacity)",
            "weights 1,3,4; values 15,20,30; cap 4",
            "35",
            "Each item can be selected at most once."
        },
        {
            "Q193",
            "DynamicProgramming",
            "Medium",
            "Grid minimum path",
            "Implement the stated behavior and document edge cases.",
            "recursive memoization",
            "int min_path_sum(const Grid& grid)",
            "1 3 1 / 1 5 1 / 4 2 1",
            "7",
            "Moves only right or down."
        },
        {
            "Q194",
            "DynamicProgramming",
            "Medium",
            "Grid minimum path",
            "Implement the stated behavior and document edge cases.",
            "single-row tabulation",
            "int min_path_sum(const Grid& grid)",
            "1 3 1 / 1 5 1 / 4 2 1",
            "7",
            "Moves only right or down."
        },
        {
            "Q195",
            "OOP",
            "Medium",
            "Library loans",
            "Implement the stated behavior and document edge cases.",
            "Book and Member classes",
            "class Library",
            "add book; borrow; return",
            "state updates correctly",
            "Reject borrowing unavailable books and returning unborrowed books."
        },
        {
            "Q196",
            "OOP",
            "Medium",
            "Library loans",
            "Implement the stated behavior and document edge cases.",
            "Library owns records and validates operations",
            "class Library",
            "add book; borrow; return",
            "state updates correctly",
            "Reject borrowing unavailable books and returning unborrowed books."
        },
        {
            "Q197",
            "OOP",
            "Medium",
            "Shape polymorphism",
            "Implement the stated behavior and document edge cases.",
            "virtual interface",
            "class Shape",
            "circle radius 2; rectangle 2x3",
            "area and perimeter",
            "Store derived shapes through owning base pointers."
        },
        {
            "Q198",
            "OOP",
            "Medium",
            "Shape polymorphism",
            "Implement the stated behavior and document edge cases.",
            "std::variant of shape types",
            "class Shape",
            "circle radius 2; rectangle 2x3",
            "area and perimeter",
            "Store derived shapes through owning base pointers."
        },
        {
            "Q199",
            "OOP",
            "Medium",
            "Bank account transfer",
            "Implement the stated behavior and document edge cases.",
            "withdraw then deposit with rollback",
            "bool transfer(Account& from, Account& to, long long amount)",
            "balance 100 and 25; transfer 30",
            "70 and 55",
            "Transfer must not lose money on failure."
        },
        {
            "Q200",
            "OOP",
            "Medium",
            "Bank account transfer",
            "Implement the stated behavior and document edge cases.",
            "validate both then commit",
            "bool transfer(Account& from, Account& to, long long amount)",
            "balance 100 and 25; transfer 30",
            "70 and 55",
            "Transfer must not lose money on failure."
        },
        {
            "Q201",
            "OOP",
            "Easy",
            "Student gradebook",
            "Implement the stated behavior and document edge cases.",
            "vector of Student records",
            "class Gradebook",
            "add marks 80,90; average",
            "85",
            "Validate mark bounds and empty class behavior."
        },
        {
            "Q202",
            "OOP",
            "Easy",
            "Student gradebook",
            "Implement the stated behavior and document edge cases.",
            "map student id to record",
            "class Gradebook",
            "add marks 80,90; average",
            "85",
            "Validate mark bounds and empty class behavior."
        },
        {
            "Q203",
            "OOP",
            "Medium",
            "Shopping cart",
            "Implement the stated behavior and document edge cases.",
            "vector of cart lines",
            "class ShoppingCart",
            "add item x2 at 499 cents",
            "998 cents",
            "Use integer cents and validate quantity."
        },
        {
            "Q204",
            "OOP",
            "Medium",
            "Shopping cart",
            "Implement the stated behavior and document edge cases.",
            "map SKU to aggregated quantity",
            "class ShoppingCart",
            "add item x2 at 499 cents",
            "998 cents",
            "Use integer cents and validate quantity."
        },
        {
            "Q205",
            "ModernCpp",
            "Easy",
            "Generic clamp",
            "Implement the stated behavior and document edge cases.",
            "if-else comparisons",
            "template<class T> T clamp(T value,T low,T high)",
            "value 12; bounds 0,10",
            "10",
            "Require a valid ordered range."
        },
        {
            "Q206",
            "ModernCpp",
            "Easy",
            "Generic clamp",
            "Implement the stated behavior and document edge cases.",
            "std::min/std::max composition",
            "template<class T> T clamp(T value,T low,T high)",
            "value 12; bounds 0,10",
            "10",
            "Require a valid ordered range."
        },
        {
            "Q207",
            "ModernCpp",
            "Medium",
            "RAII file owner",
            "Implement the stated behavior and document edge cases.",
            "unique_ptr with custom deleter",
            "class FileHandle",
            "open and read a file",
            "resource closes once",
            "Disable copying and support moving."
        },
        {
            "Q208",
            "ModernCpp",
            "Medium",
            "RAII file owner",
            "Implement the stated behavior and document edge cases.",
            "small move-only wrapper",
            "class FileHandle",
            "open and read a file",
            "resource closes once",
            "Disable copying and support moving."
        },
        {
            "Q209",
            "ModernCpp",
            "Easy",
            "Optional parsing",
            "Implement the stated behavior and document edge cases.",
            "stringstream with end check",
            "std::optional<int> parse_number(std::string_view text)",
            "42x",
            "empty",
            "Reject trailing characters and overflow."
        },
        {
            "Q210",
            "ModernCpp",
            "Easy",
            "Optional parsing",
            "Implement the stated behavior and document edge cases.",
            "from_chars",
            "std::optional<int> parse_number(std::string_view text)",
            "42x",
            "empty",
            "Reject trailing characters and overflow."
        },
        {
            "Q211",
            "ModernCpp",
            "Medium",
            "Variant message",
            "Implement the stated behavior and document edge cases.",
            "std::visit with overloaded lambdas",
            "using Message = std::variant<Text, Number, Quit>",
            "Text{\"hello\"}",
            "hello",
            "Handle every alternative at compile time."
        },
        {
            "Q212",
            "ModernCpp",
            "Medium",
            "Variant message",
            "Implement the stated behavior and document edge cases.",
            "std::get_if dispatch",
            "using Message = std::variant<Text, Number, Quit>",
            "Text{\"hello\"}",
            "hello",
            "Handle every alternative at compile time."
        },
        {
            "Q213",
            "ModernCpp",
            "Easy",
            "Transform pipeline",
            "Implement the stated behavior and document edge cases.",
            "copy_if then transform",
            "std::vector<int> process(const std::vector<int>& values)",
            "1 2 3 4",
            "4 9 16",
            "Keep even inputs and square them."
        },
        {
            "Q214",
            "ModernCpp",
            "Easy",
            "Transform pipeline",
            "Implement the stated behavior and document edge cases.",
            "single loop with back_inserter",
            "std::vector<int> process(const std::vector<int>& values)",
            "1 2 3 4",
            "4 9 16",
            "Keep even inputs and square them."
        },
        {
            "Q215",
            "Applied",
            "Easy",
            "Invoice total",
            "Implement the stated behavior and document edge cases.",
            "validate then sum",
            "long long total_cents(const std::vector<Line>& lines)",
            "2 items at 350 cents",
            "700",
            "Reject negative price and guard overflow."
        },
        {
            "Q216",
            "Applied",
            "Easy",
            "Invoice total",
            "Implement the stated behavior and document edge cases.",
            "checked multiply-accumulate",
            "long long total_cents(const std::vector<Line>& lines)",
            "2 items at 350 cents",
            "700",
            "Reject negative price and guard overflow."
        },
        {
            "Q217",
            "Applied",
            "Medium",
            "Inventory restock",
            "Implement the stated behavior and document edge cases.",
            "find then update",
            "bool restock(Inventory& inventory, std::string_view sku, unsigned amount)",
            "sku A, quantity 4, add 3",
            "quantity 7",
            "Reject unknown SKU and unsigned overflow."
        },
        {
            "Q218",
            "Applied",
            "Medium",
            "Inventory restock",
            "Implement the stated behavior and document edge cases.",
            "map insert_or_assign policy",
            "bool restock(Inventory& inventory, std::string_view sku, unsigned amount)",
            "sku A, quantity 4, add 3",
            "quantity 7",
            "Reject unknown SKU and unsigned overflow."
        },
        {
            "Q219",
            "Applied",
            "Easy",
            "Meeting conflict",
            "Implement the stated behavior and document edge cases.",
            "compare every pair",
            "bool schedule_valid(std::vector<Meeting> meetings)",
            "9-10, 10-11",
            "true",
            "Back-to-back meetings are allowed."
        },
        {
            "Q220",
            "Applied",
            "Easy",
            "Meeting conflict",
            "Implement the stated behavior and document edge cases.",
            "sort by start then scan",
            "bool schedule_valid(std::vector<Meeting> meetings)",
            "9-10, 10-11",
            "true",
            "Back-to-back meetings are allowed."
        },
        {
            "Q221",
            "Applied",
            "Medium",
            "Select meetings",
            "Implement the stated behavior and document edge cases.",
            "try subsets for small n",
            "std::vector<Meeting> select(std::vector<Meeting> meetings)",
            "1-3,2-4,3-5",
            "1-3 and 3-5",
            "Maximize count of non-overlapping intervals."
        },
        {
            "Q222",
            "Applied",
            "Medium",
            "Select meetings",
            "Implement the stated behavior and document edge cases.",
            "earliest finishing greedy",
            "std::vector<Meeting> select(std::vector<Meeting> meetings)",
            "1-3,2-4,3-5",
            "1-3 and 3-5",
            "Maximize count of non-overlapping intervals."
        },
        {
            "Q223",
            "Applied",
            "Medium",
            "CSV field escaping",
            "Implement the stated behavior and document edge cases.",
            "scan and build result",
            "std::string csv_escape(std::string_view field)",
            "two, items",
            "\"two, items\"",
            "Double embedded quotes and quote fields containing comma, quote, or newline."
        },
        {
            "Q224",
            "Applied",
            "Medium",
            "CSV field escaping",
            "Implement the stated behavior and document edge cases.",
            "detect quote need then append escaped characters",
            "std::string csv_escape(std::string_view field)",
            "two, items",
            "\"two, items\"",
            "Double embedded quotes and quote fields containing comma, quote, or newline."
        },
        {
            "Q225",
            "Applied",
            "Easy",
            "Word frequency report",
            "Implement the stated behavior and document edge cases.",
            "tokenize then count",
            "std::map<std::string,int> frequencies(std::string_view text)",
            "Hi hi!",
            "hi:2",
            "Ignore case and punctuation."
        },
        {
            "Q226",
            "Applied",
            "Easy",
            "Word frequency report",
            "Implement the stated behavior and document edge cases.",
            "single-pass character state",
            "std::map<std::string,int> frequencies(std::string_view text)",
            "Hi hi!",
            "hi:2",
            "Ignore case and punctuation."
        },
        {
            "Q227",
            "Applied",
            "Hard",
            "Rate limiter",
            "Implement the stated behavior and document edge cases.",
            "queue every request",
            "bool allow(RequestTime now)",
            "limit 3 per 10 seconds",
            "accept/reject",
            "Old timestamps expire at the window boundary."
        },
        {
            "Q228",
            "Applied",
            "Hard",
            "Rate limiter",
            "Implement the stated behavior and document edge cases.",
            "prune timestamp deque",
            "bool allow(RequestTime now)",
            "limit 3 per 10 seconds",
            "accept/reject",
            "Old timestamps expire at the window boundary."
        },
        {
            "Q229",
            "Applied",
            "Easy",
            "Temperature summaries",
            "Implement the stated behavior and document edge cases.",
            "sort then inspect",
            "Summary summarize(const std::vector<double>& values)",
            "18,20,22",
            "min 18 max 22 mean 20",
            "Reject empty data and non-finite readings."
        },
        {
            "Q230",
            "Applied",
            "Easy",
            "Temperature summaries",
            "Implement the stated behavior and document edge cases.",
            "one-pass min/max/sum",
            "Summary summarize(const std::vector<double>& values)",
            "18,20,22",
            "min 18 max 22 mean 20",
            "Reject empty data and non-finite readings."
        },
        {
            "Q231",
            "Applied",
            "Medium",
            "Bank transaction ledger",
            "Implement the stated behavior and document edge cases.",
            "replay into scalar",
            "Balance reconcile(const std::vector<Transaction>& log)",
            "deposit 100; withdraw 25",
            "75",
            "Reject overdraft and preserve transaction order."
        },
        {
            "Q232",
            "Applied",
            "Medium",
            "Bank transaction ledger",
            "Implement the stated behavior and document edge cases.",
            "validate into staged balance then commit",
            "Balance reconcile(const std::vector<Transaction>& log)",
            "deposit 100; withdraw 25",
            "75",
            "Reject overdraft and preserve transaction order."
        },
        {
            "Q233",
            "Applied",
            "Medium",
            "URL query parser",
            "Implement the stated behavior and document edge cases.",
            "split string into pairs",
            "std::map<std::string,std::string> parse_query(std::string_view url)",
            "/p?a=1&b=two",
            "a:1 b:two",
            "Handle missing values and percent escapes."
        },
        {
            "Q234",
            "Applied",
            "Medium",
            "URL query parser",
            "Implement the stated behavior and document edge cases.",
            "single-pass delimiter state",
            "std::map<std::string,std::string> parse_query(std::string_view url)",
            "/p?a=1&b=two",
            "a:1 b:two",
            "Handle missing values and percent escapes."
        },
        {
            "Q235",
            "Applied",
            "Medium",
            "Seat reservation",
            "Implement the stated behavior and document edge cases.",
            "2D boolean array",
            "bool reserve(SeatMap& seats, int row, int seat)",
            "reserve row 2 seat 3",
            "success",
            "Reject out-of-range and already reserved seats."
        },
        {
            "Q236",
            "Applied",
            "Medium",
            "Seat reservation",
            "Implement the stated behavior and document edge cases.",
            "set of encoded seat keys",
            "bool reserve(SeatMap& seats, int row, int seat)",
            "reserve row 2 seat 3",
            "success",
            "Reject out-of-range and already reserved seats."
        },
        {
            "Q237",
            "Applied",
            "Easy",
            "Parking fee",
            "Implement the stated behavior and document edge cases.",
            "simulate billing intervals",
            "long long parking_fee(int entry, int exit)",
            "08:30 to 10:00",
            "fee by policy",
            "Validate times and round partial billing units as specified."
        },
        {
            "Q238",
            "Applied",
            "Easy",
            "Parking fee",
            "Implement the stated behavior and document edge cases.",
            "duration arithmetic and ceiling division",
            "long long parking_fee(int entry, int exit)",
            "08:30 to 10:00",
            "fee by policy",
            "Validate times and round partial billing units as specified."
        },
        {
            "Q239",
            "Applied",
            "Medium",
            "Payroll summary",
            "Implement the stated behavior and document edge cases.",
            "calculate employee-by-employee",
            "PayrollReport payroll(const std::vector<Employee>& staff)",
            "hourly rate 20, hours 42",
            "gross with overtime",
            "Apply overtime after 40 hours and guard invalid entries."
        },
        {
            "Q240",
            "Applied",
            "Medium",
            "Payroll summary",
            "Implement the stated behavior and document edge cases.",
            "separate pure pay calculation from report aggregation",
            "PayrollReport payroll(const std::vector<Employee>& staff)",
            "hourly rate 20, hours 42",
            "gross with overtime",
            "Apply overtime after 40 hours and guard invalid entries."
        },
        {
            "Q241",
            "Applied",
            "Medium",
            "Command parser",
            "Implement the stated behavior and document edge cases.",
            "stringstream tokenization",
            "Command parse(std::string_view line)",
            "MOVE 4 7",
            "Move{4,7}",
            "Reject missing, extra, or malformed arguments."
        },
        {
            "Q242",
            "Applied",
            "Medium",
            "Command parser",
            "Implement the stated behavior and document edge cases.",
            "tokenize then validate with from_chars",
            "Command parse(std::string_view line)",
            "MOVE 4 7",
            "Move{4,7}",
            "Reject missing, extra, or malformed arguments."
        },
        {
            "Q243",
            "Applied",
            "Medium",
            "Task priority queue",
            "Implement the stated behavior and document edge cases.",
            "sort vector on pop",
            "class TaskScheduler",
            "add priorities 2,5; pop",
            "priority 5 first",
            "Define stable ordering for equal priorities."
        },
        {
            "Q244",
            "Applied",
            "Medium",
            "Task priority queue",
            "Implement the stated behavior and document edge cases.",
            "heap plus insertion sequence",
            "class TaskScheduler",
            "add priorities 2,5; pop",
            "priority 5 first",
            "Define stable ordering for equal priorities."
        },
        {
            "Q245",
            "Applied",
            "Medium",
            "Retry backoff",
            "Implement the stated behavior and document edge cases.",
            "repeated doubling",
            "std::vector<int> delays(int attempts, int base, int cap)",
            "5, 100, 500",
            "100 200 400 500 500",
            "Cap exponential growth without overflow."
        },
        {
            "Q246",
            "Applied",
            "Medium",
            "Retry backoff",
            "Implement the stated behavior and document edge cases.",
            "checked shift or capped recurrence",
            "std::vector<int> delays(int attempts, int base, int cap)",
            "5, 100, 500",
            "100 200 400 500 500",
            "Cap exponential growth without overflow."
        },
        {
            "Q247",
            "Applied",
            "Easy",
            "File extension count",
            "Implement the stated behavior and document edge cases.",
            "find last dot in each basename",
            "std::map<std::string,int> count_extensions(const std::vector<std::string>& paths)",
            "a.cpp b.cpp c.txt",
            "cpp:2 txt:1",
            "Handle hidden files and paths without extension by policy."
        },
        {
            "Q248",
            "Applied",
            "Easy",
            "File extension count",
            "Implement the stated behavior and document edge cases.",
            "filesystem path extension",
            "std::map<std::string,int> count_extensions(const std::vector<std::string>& paths)",
            "a.cpp b.cpp c.txt",
            "cpp:2 txt:1",
            "Handle hidden files and paths without extension by policy."
        },
        {
            "Q249",
            "Applied",
            "Easy",
            "Pagination",
            "Implement the stated behavior and document edge cases.",
            "copy selected indices",
            "Page page_of(const std::vector<Row>& rows, std::size_t page, std::size_t size)",
            "page 1 size 3",
            "rows 3..5",
            "Define zero-based pages and handle empty/out-of-range pages."
        },
        {
            "Q250",
            "Applied",
            "Easy",
            "Pagination",
            "Implement the stated behavior and document edge cases.",
            "iterator range with clamped bounds",
            "Page page_of(const std::vector<Row>& rows, std::size_t page, std::size_t size)",
            "page 1 size 3",
            "rows 3..5",
            "Define zero-based pages and handle empty/out-of-range pages."
        },
    };
    return questions;
}

inline std::vector<const Question*> by_topic(std::string_view topic) {
    std::vector<const Question*> result;
    for (const Question& question : all())
        if (question.topic == topic) result.push_back(&question);
    return result;
}

inline const Question* find(std::string_view id) {
    const auto& questions = all();
    const auto found = std::find_if(questions.begin(), questions.end(),
        [&](const Question& question) { return question.id == id; });
    return found == questions.end() ? nullptr : &*found;
}

inline void print_question(std::ostream& output, const Question& question) {
    output << question.id << " [" << question.topic << ", " << question.difficulty << "] ";
    output << question.title << '\n';
    output << "  Task: " << question.task << '\n';
    output << "  Approach: " << question.method << '\n';
    output << "  API: " << question.signature << '\n';
    output << "  Sample: " << question.sample << '\n';
    output << "  Expected: " << question.expected << '\n';
    output << "  Extension: " << question.extension << '\n';
}

inline void demo(std::ostream& output) {
    output << "Practice questions: " << all().size() << '\n';
    for (const Question& question : all()) print_question(output, question);
}

} // namespace practice_bank

// -----------------------------------------------------------------------------
// Demonstration registry. Every demo is independent and uses fixed sample data.
// -----------------------------------------------------------------------------
using Demo = void (*)(std::ostream&);

inline const std::map<std::string_view, Demo>& demos() {
    static const std::map<std::string_view, Demo> registry{
        {"basics", basics::demo},
        {"math", mathematics::demo},
        {"patterns", patterns::demo},
        {"sequences", sequences::demo},
        {"strings", strings::demo},
        {"searching", searching::demo},
        {"sorting", sorting::demo},
        {"recursion", recursion::demo},
        {"linked-lists", linked_lists::demo},
        {"linear-structures", linear_structures::demo},
        {"trees", trees::demo},
        {"graphs", graphs::demo},
        {"associative", associative_structures::demo},
        {"stl-practice", stl_practice::demo},
        {"dynamic-programming", dynamic_programming::demo},
        {"oop", object_oriented::demo},
        {"modern-cpp", modern_cpp::demo},
        {"applied", applied::demo},
        {"practice", practice_bank::demo}
    };
    return registry;
}

inline int run(std::ostream& output, int argc, char** argv) {
    if (argc < 2) {
        output << "Usage: guide <topic> | --list | --questions | --question Q001 | all\n";
        output << "Run --list for demos or --questions for the practice bank.\n";
        return 0;
    }
    if (requested == "--questions") {
        if (argc < 3) {
            practice_bank::demo(output);
        } else {
            const auto selected = practice_bank::by_topic(argv[2]);
            if (selected.empty()) {
                output << "No questions found for topic: " << argv[2] << '\n';
                return 2;
            }
            output << selected.size() << " questions for " << argv[2] << ":\n";
            for (const auto* question : selected) practice_bank::print_question(output, *question);
        }
        return 0;
    }
    if (requested == "--question" && argc >= 3) {
        const auto* question = practice_bank::find(argv[2]);
        if (!question) {
            output << "Unknown question id: " << argv[2] << '\n';
            return 2;
        }
        practice_bank::print_question(output, *question);
        return 0;
    }
    const std::string_view requested = argv[1];
    if (requested == "--list") {
        output << "Available topics:\n";
        for (const auto& [name, demo] : demos()) {
            (void)demo;
            output << "  " << name << '\n';
        }
        return 0;
    }
    if (requested == "all") {
        for (const auto& [name, demo] : demos()) {
            output << "\n=== " << name << " ===\n";
            demo(output);
        }
        return 0;
    }
    const auto found = demos().find(requested);
    if (found == demos().end()) {
        output << "Unknown topic: " << requested << "\nUse --list to see available topics.\n";
        return 2;
    }
    found->second(output);
    return 0;
}

} // namespace guide

int main(int argc, char** argv) {
    return guide::run(std::cout, argc, argv);
}

