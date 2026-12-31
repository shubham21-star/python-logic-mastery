/*
 * CCompleteGuide.c -- standalone C11 programming and DSA guide.
 * Build: cc -std=c11 -Wall -Wextra -pedantic CCompleteGuide.c -o cguide
 * Run:   ./cguide --list | ./cguide basics | ./cguide --questions
 */
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define ARRAY_LENGTH(array) (sizeof(array) / sizeof((array)[0]))
#define MAX_TEXT 512

typedef struct {
    int *data;
    size_t size;
    size_t capacity;
} IntVector;

static bool vector_init(IntVector *vector, size_t capacity) {
    vector->data = capacity ? malloc(capacity * sizeof(*vector->data)) : NULL;
    vector->size = 0;
    vector->capacity = capacity;
    return capacity == 0 || vector->data != NULL;
}

static bool vector_push(IntVector *vector, int value) {
    if (vector->size == vector->capacity) {
        size_t next_capacity = vector->capacity ? vector->capacity * 2 : 4;
        if (next_capacity > SIZE_MAX / sizeof(*vector->data)) return false;
        int *next = realloc(vector->data, next_capacity * sizeof(*next));
        if (next == NULL) return false;
        vector->data = next;
        vector->capacity = next_capacity;
    }
    vector->data[vector->size++] = value;
    return true;
}

static void vector_destroy(IntVector *vector) {
    free(vector->data);
    vector->data = NULL;
    vector->size = vector->capacity = 0;
}

/* 01. Basic types, expressions, input, and control flow. */
static int sign_of(int value) { return (value > 0) - (value < 0); }
static bool is_even(int value) { return value % 2 == 0; }

static bool leap_year(int year) {
    return year > 0 && (year % 400 == 0 || (year % 4 == 0 && year % 100 != 0));
}

static int maximum_of_three(int a, int b, int c) {
    int maximum = a;
    if (b > maximum) maximum = b;
    if (c > maximum) maximum = c;
    return maximum;
}

static char grade_for(double percent) {
    if (percent < 0.0 || percent > 100.0) return '?';
    if (percent >= 90.0) return 'A';
    if (percent >= 80.0) return 'B';
    if (percent >= 70.0) return 'C';
    if (percent >= 60.0) return 'D';
    if (percent >= 40.0) return 'E';
    return 'F';
}

static double celsius_to_fahrenheit(double celsius) {
    return celsius * 9.0 / 5.0 + 32.0;
}

static bool safe_divide(double numerator, double denominator, double *result) {
    if (denominator == 0.0 || result == NULL) return false;
    *result = numerator / denominator;
    return true;
}

static int compare_ints(const void *left, const void *right) {
    const int a = *(const int *)left;
    const int b = *(const int *)right;
    return (a > b) - (a < b);
}

static bool valid_triangle(double a, double b, double c) {
    return a > 0 && b > 0 && c > 0 && a + b > c && a + c > b && b + c > a;
}

static const char *triangle_kind(double a, double b, double c) {
    if (!valid_triangle(a, b, c)) return "invalid";
    if (a == b && b == c) return "equilateral";
    if (a == b || b == c || a == c) return "isosceles";
    return "scalene";
}

static long long arithmetic_sum(long long first, long long last) {
    if (last < first) return 0;
    long long count = last - first + 1;
    return count * (first + last) / 2;
}

static void print_table(int value, int through) {
    for (int multiplier = 1; multiplier <= through; ++multiplier)
        printf("%d x %d = %d\n", value, multiplier, value * multiplier);
}

static void print_rectangle(size_t rows, size_t columns, char fill) {
    for (size_t row = 0; row < rows; ++row) {
        for (size_t column = 0; column < columns; ++column) putchar(fill);
        putchar('\n');
    }
}

static void print_pyramid(size_t height, char fill) {
    for (size_t row = 1; row <= height; ++row) {
        for (size_t space = row; space < height; ++space) putchar(' ');
        for (size_t mark = 0; mark < row * 2 - 1; ++mark) putchar(fill);
        putchar('\n');
    }
}

/* 02. Number theory and digit-processing examples. */
static unsigned gcd_iterative(unsigned a, unsigned b) {
    while (b != 0) {
        unsigned remainder = a % b;
        a = b;
        b = remainder;
    }
    return a;
}

static unsigned gcd_recursive(unsigned a, unsigned b) {
    return b == 0 ? a : gcd_recursive(b, a % b);
}

static bool lcm_checked(unsigned a, unsigned b, unsigned *result) {
    if (result == NULL) return false;
    if (a == 0 || b == 0) { *result = 0; return true; }
    unsigned reduced = a / gcd_iterative(a, b);
    if (reduced > UINT_MAX / b) return false;
    *result = reduced * b;
    return true;
}

static bool is_prime(unsigned value) {
    if (value < 2) return false;
    if (value % 2 == 0) return value == 2;
    for (unsigned divisor = 3; divisor <= value / divisor; divisor += 2)
        if (value % divisor == 0) return false;
    return true;
}

static void sieve(bool *prime, size_t limit) {
    if (prime == NULL) return;
    for (size_t i = 0; i <= limit; ++i) prime[i] = true;
    if (limit >= 0) prime[0] = false;
    if (limit >= 1) prime[1] = false;
    for (size_t p = 2; p <= limit / p; ++p)
        if (prime[p])
            for (size_t multiple = p * p; multiple <= limit; multiple += p)
                prime[multiple] = false;
}

static unsigned digit_count(unsigned long long value) {
    unsigned count = 1;
    while (value >= 10) { value /= 10; ++count; }
    return count;
}

static unsigned long long digit_sum(unsigned long long value) {
    unsigned long long sum = 0;
    while (value != 0) { sum += value % 10; value /= 10; }
    return sum;
}

static bool reverse_number(unsigned long long value, unsigned long long *result) {
    unsigned long long reversed = 0;
    while (value != 0) {
        unsigned digit = (unsigned)(value % 10);
        if (reversed > (ULLONG_MAX - digit) / 10) return false;
        reversed = reversed * 10 + digit;
        value /= 10;
    }
    if (result == NULL) return false;
    *result = reversed;
    return true;
}

static bool is_palindrome_number(unsigned long long value) {
    unsigned long long reversed;
    return reverse_number(value, &reversed) && value == reversed;
}

static bool is_armstrong(unsigned value) {
    unsigned digits = digit_count(value);
    unsigned remaining = value;
    unsigned long long total = 0;
    do {
        unsigned digit = remaining % 10;
        unsigned long long power = 1;
        for (unsigned i = 0; i < digits; ++i) power *= digit;
        total += power;
        remaining /= 10;
    } while (remaining != 0);
    return total == value;
}

static unsigned long long fibonacci(unsigned n) {
    unsigned long long previous = 0, current = 1;
    if (n > 93) return ULLONG_MAX;
    for (unsigned index = 0; index < n; ++index) {
        unsigned long long next = previous + current;
        previous = current;
        current = next;
    }
    return previous;
}

static bool factorial_checked(unsigned n, unsigned long long *result) {
    unsigned long long value = 1;
    if (result == NULL) return false;
    for (unsigned factor = 2; factor <= n; ++factor) {
        if (value > ULLONG_MAX / factor) return false;
        value *= factor;
    }
    *result = value;
    return true;
}

static unsigned long long power_integer(unsigned long long base, unsigned exponent) {
    unsigned long long result = 1;
    while (exponent != 0) {
        if (exponent & 1U) result *= base;
        exponent >>= 1U;
        if (exponent != 0) base *= base;
    }
    return result;
}

static void print_binary(unsigned value) {
    char bits[sizeof(value) * CHAR_BIT + 1];
    size_t used = 0;
    do { bits[used++] = (char)('0' + value % 2); value /= 2; } while (value != 0);
    while (used > 0) putchar(bits[--used]);
    putchar('\n');
}

/* 03. Arrays, matrices, and common sequence algorithms. */
static long long array_sum(const int *values, size_t count) {
    long long total = 0;
    for (size_t i = 0; i < count; ++i) total += values[i];
    return total;
}

static void reverse_array(int *values, size_t count) {
    for (size_t left = 0, right = count; left < right && left < --right; ++left) {
        int temporary = values[left]; values[left] = values[right]; values[right] = temporary;
    }
}

static void rotate_left(int *values, size_t count, size_t amount) {
    if (count == 0) return;
    amount %= count;
    for (size_t shift = 0; shift < amount; ++shift) {
        int first = values[0];
        for (size_t i = 1; i < count; ++i) values[i - 1] = values[i];
        values[count - 1] = first;
    }
}

static bool second_largest_distinct(const int *values, size_t count, int *result) {
    bool has_largest = false, has_second = false;
    int largest = 0, second = 0;
    for (size_t i = 0; i < count; ++i) {
        int value = values[i];
        if (!has_largest || value > largest) {
            if (has_largest) { second = largest; has_second = true; }
            largest = value; has_largest = true;
        } else if (value < largest && (!has_second || value > second)) {
            second = value; has_second = true;
        }
    }
    if (!has_second || result == NULL) return false;
    *result = second;
    return true;
}

static long long maximum_subarray_sum(const int *values, size_t count) {
    if (count == 0) return 0;
    long long current = values[0], best = current;
    for (size_t i = 1; i < count; ++i) {
        current = current + values[i] > values[i] ? current + values[i] : values[i];
        if (current > best) best = current;
    }
    return best;
}

static bool two_sum_indices(const int *values, size_t count, int target,
                            size_t *first_index, size_t *second_index) {
    for (size_t left = 0; left < count; ++left)
        for (size_t right = left + 1; right < count; ++right)
            if ((long long)values[left] + values[right] == target) {
                if (first_index) *first_index = left;
                if (second_index) *second_index = right;
                return true;
            }
    return false;
}

static void move_zeroes(int *values, size_t count) {
    size_t write = 0;
    for (size_t read = 0; read < count; ++read)
        if (values[read] != 0) values[write++] = values[read];
    while (write < count) values[write++] = 0;
}

static bool matrix_transpose(const int *matrix, size_t rows, size_t columns, int *output) {
    if (matrix == NULL || output == NULL) return false;
    for (size_t row = 0; row < rows; ++row)
        for (size_t column = 0; column < columns; ++column)
            output[column * rows + row] = matrix[row * columns + column];
    return true;
}

static void print_spiral(const int *matrix, size_t rows, size_t columns) {
    if (rows == 0 || columns == 0) return;
    size_t top = 0, bottom = rows - 1, left = 0, right = columns - 1;
    while (top <= bottom && left <= right) {
        for (size_t c = left; c <= right; ++c) printf("%d ", matrix[top * columns + c]);
        ++top;
        for (size_t r = top; r <= bottom; ++r) printf("%d ", matrix[r * columns + right]);
        if (right == 0) break;
        --right;
        if (top <= bottom) {
            for (size_t c = right + 1; c-- > left;) printf("%d ", matrix[bottom * columns + c]);
            if (bottom == 0) break;
            --bottom;
        }
        if (left <= right)
            for (size_t r = bottom + 1; r-- > top;) printf("%d ", matrix[r * columns + left]);
        ++left;
    }
    putchar('\n');
}

/* 04. Strings: every input buffer is expected to be null-terminated. */
static size_t string_length(const char *text) {
    size_t length = 0;
    while (text[length] != '\0') ++length;
    return length;
}

static void string_reverse(char *text) {
    size_t left = 0, right = string_length(text);
    while (left < right && left < --right) {
        char temporary = text[left]; text[left++] = text[right]; text[right] = temporary;
    }
}

static bool string_palindrome(const char *text) {
    size_t left = 0, right = string_length(text);
    while (left < right) if (text[left++] != text[--right]) return false;
    return true;
}

static bool relaxed_palindrome(const char *text) {
    size_t left = 0, right = string_length(text);
    while (left < right) {
        while (left < right && !isalnum((unsigned char)text[left])) ++left;
        while (left < right && !isalnum((unsigned char)text[right - 1])) --right;
        if (left < right && tolower((unsigned char)text[left]) != tolower((unsigned char)text[right - 1]))
            return false;
        ++left;
        if (right > 0) --right;
    }
    return true;
}

static bool strings_anagram(const char *left, const char *right) {
    int counts[UCHAR_MAX + 1] = {0};
    while (*left) ++counts[(unsigned char)*left++];
    while (*right) if (--counts[(unsigned char)*right++] < 0) return false;
    for (size_t i = 0; i < ARRAY_LENGTH(counts); ++i) if (counts[i] != 0) return false;
    return true;
}

static char first_non_repeating(const char *text) {
    size_t counts[UCHAR_MAX + 1] = {0};
    for (const unsigned char *p = (const unsigned char *)text; *p; ++p) ++counts[*p];
    for (const unsigned char *p = (const unsigned char *)text; *p; ++p)
        if (counts[*p] == 1) return (char)*p;
    return '\0';
}

static size_t longest_unique_substring(const char *text) {
    size_t last_seen[UCHAR_MAX + 1];
    for (size_t i = 0; i < ARRAY_LENGTH(last_seen); ++i) last_seen[i] = SIZE_MAX;
    size_t start = 0, best = 0;
    for (size_t i = 0; text[i]; ++i) {
        unsigned char ch = (unsigned char)text[i];
        if (last_seen[ch] != SIZE_MAX && last_seen[ch] >= start) start = last_seen[ch] + 1;
        last_seen[ch] = i;
        if (i - start + 1 > best) best = i - start + 1;
    }
    return best;
}

static void trim_spaces(char *text) {
    size_t begin = 0, end = string_length(text);
    while (begin < end && isspace((unsigned char)text[begin])) ++begin;
    while (end > begin && isspace((unsigned char)text[end - 1])) --end;
    size_t count = end - begin;
    memmove(text, text + begin, count);
    text[count] = '\0';
}

static size_t kmp_prefix(const char *pattern, size_t *prefix) {
    size_t length = string_length(pattern);
    if (length == 0) return 0;
    prefix[0] = 0;
    size_t matched = 0;
    for (size_t i = 1; i < length;) {
        if (pattern[i] == pattern[matched]) prefix[i++] = ++matched;
        else if (matched) matched = prefix[matched - 1];
        else prefix[i++] = 0;
    }
    return length;
}

static const char *find_substring(const char *text, const char *pattern) {
    if (*pattern == '\0') return text;
    return strstr(text, pattern);
}

/* 05. Searching and sorting. */
static int linear_search(const int *values, size_t count, int target) {
    for (size_t i = 0; i < count; ++i) if (values[i] == target) return (int)i;
    return -1;
}

static int binary_search_iterative(const int *values, size_t count, int target) {
    size_t low = 0, high = count;
    while (low < high) {
        size_t middle = low + (high - low) / 2;
        if (values[middle] < target) low = middle + 1;
        else if (values[middle] > target) high = middle;
        else return (int)middle;
    }
    return -1;
}

static void bubble_sort(int *values, size_t count) {
    for (size_t end = count; end > 1; --end) {
        bool changed = false;
        for (size_t i = 1; i < end; ++i)
            if (values[i - 1] > values[i]) {
                int temporary = values[i - 1]; values[i - 1] = values[i]; values[i] = temporary;
                changed = true;
            }
        if (!changed) break;
    }
}

static void insertion_sort(int *values, size_t count) {
    for (size_t i = 1; i < count; ++i) {
        int item = values[i];
        size_t hole = i;
        while (hole > 0 && values[hole - 1] > item) {
            values[hole] = values[hole - 1];
            --hole;
        }
        values[hole] = item;
    }
}

static void selection_sort(int *values, size_t count) {
    for (size_t first = 0; first < count; ++first) {
        size_t smallest = first;
        for (size_t candidate = first + 1; candidate < count; ++candidate)
            if (values[candidate] < values[smallest]) smallest = candidate;
        int temporary = values[first]; values[first] = values[smallest]; values[smallest] = temporary;
    }
}

static void merge_ranges(int *values, int *buffer, size_t first, size_t middle, size_t last) {
    size_t left = first, right = middle, output = first;
    while (left < middle && right < last)
        buffer[output++] = values[left] <= values[right] ? values[left++] : values[right++];
    while (left < middle) buffer[output++] = values[left++];
    while (right < last) buffer[output++] = values[right++];
    for (size_t i = first; i < last; ++i) values[i] = buffer[i];
}

static void merge_sort_range(int *values, int *buffer, size_t first, size_t last) {
    if (last - first < 2) return;
    size_t middle = first + (last - first) / 2;
    merge_sort_range(values, buffer, first, middle);
    merge_sort_range(values, buffer, middle, last);
    merge_ranges(values, buffer, first, middle, last);
}

static bool merge_sort(int *values, size_t count) {
    int *buffer = count ? malloc(count * sizeof(*buffer)) : NULL;
    if (count && buffer == NULL) return false;
    merge_sort_range(values, buffer, 0, count);
    free(buffer);
    return true;
}

static size_t partition_lomuto(int *values, size_t low, size_t high) {
    int pivot = values[high];
    size_t boundary = low;
    for (size_t i = low; i < high; ++i)
        if (values[i] <= pivot) {
            int temporary = values[i]; values[i] = values[boundary]; values[boundary++] = temporary;
        }
    int temporary = values[boundary]; values[boundary] = values[high]; values[high] = temporary;
    return boundary;
}

static void quick_sort_range(int *values, size_t low, size_t high) {
    if (low >= high) return;
    size_t pivot = partition_lomuto(values, low, high);
    if (pivot > low) quick_sort_range(values, low, pivot - 1);
    if (pivot < high) quick_sort_range(values, pivot + 1, high);
}

static void quick_sort(int *values, size_t count) {
    if (count > 1) quick_sort_range(values, 0, count - 1);
}

/* 06. Recursion and backtracking. */
static unsigned long long recursive_sum(unsigned n) {
    return n == 0 ? 0 : n + recursive_sum(n - 1);
}

static unsigned long long recursive_power(unsigned long long base, unsigned exponent) {
    if (exponent == 0) return 1;
    unsigned long long half = recursive_power(base, exponent / 2);
    return exponent % 2 == 0 ? half * half : half * half * base;
}

static void print_subsets_rec(const int *values, size_t count, size_t index,
                              int *chosen, size_t used) {
    if (index == count) {
        putchar('{');
        for (size_t i = 0; i < used; ++i) printf("%s%d", i ? "," : "", chosen[i]);
        puts("}");
        return;
    }
    print_subsets_rec(values, count, index + 1, chosen, used);
    chosen[used] = values[index];
    print_subsets_rec(values, count, index + 1, chosen, used + 1);
}

static void print_subsets(const int *values, size_t count) {
    int *chosen = count ? malloc(count * sizeof(*chosen)) : NULL;
    if (count && chosen == NULL) return;
    print_subsets_rec(values, count, 0, chosen, 0);
    free(chosen);
}

static void hanoi(unsigned disks, char source, char auxiliary, char destination) {
    if (disks == 0) return;
    hanoi(disks - 1, source, destination, auxiliary);
    printf("move disk %u: %c -> %c\n", disks, source, destination);
    hanoi(disks - 1, auxiliary, source, destination);
}

/* 07. Stack, queue, and linked list using explicit C ownership. */
typedef struct { int *items; size_t size; size_t capacity; } IntStack;

static bool stack_init(IntStack *stack, size_t capacity) {
    stack->items = capacity ? malloc(capacity * sizeof(*stack->items)) : NULL;
    stack->size = 0; stack->capacity = capacity;
    return capacity == 0 || stack->items != NULL;
}

static bool stack_push(IntStack *stack, int value) {
    if (stack->size == stack->capacity) return false;
    stack->items[stack->size++] = value;
    return true;
}

static bool stack_pop(IntStack *stack, int *value) {
    if (stack->size == 0) return false;
    if (value) *value = stack->items[--stack->size];
    else --stack->size;
    return true;
}

typedef struct { int *items; size_t capacity; size_t head; size_t size; } IntQueue;

static bool queue_init(IntQueue *queue, size_t capacity) {
    if (capacity == 0) return false;
    queue->items = malloc(capacity * sizeof(*queue->items));
    queue->capacity = capacity; queue->head = queue->size = 0;
    return queue->items != NULL;
}

static bool queue_push(IntQueue *queue, int value) {
    if (queue->size == queue->capacity) return false;
    size_t tail = (queue->head + queue->size) % queue->capacity;
    queue->items[tail] = value;
    ++queue->size;
    return true;
}

static bool queue_pop(IntQueue *queue, int *value) {
    if (queue->size == 0) return false;
    if (value) *value = queue->items[queue->head];
    queue->head = (queue->head + 1) % queue->capacity;
    --queue->size;
    return true;
}

typedef struct ListNode { int value; struct ListNode *next; } ListNode;

static bool list_push_front(ListNode **head, int value) {
    ListNode *node = malloc(sizeof(*node));
    if (node == NULL) return false;
    node->value = value; node->next = *head; *head = node;
    return true;
}

static void list_free(ListNode **head) {
    while (*head) {
        ListNode *next = (*head)->next;
        free(*head);
        *head = next;
    }
}

static void list_reverse(ListNode **head) {
    ListNode *previous = NULL, *current = *head;
    while (current) {
        ListNode *next = current->next;
        current->next = previous; previous = current; current = next;
    }
    *head = previous;
}

/* 08. Binary search tree. Caller owns and frees every node. */
typedef struct TreeNode { int value; struct TreeNode *left, *right; } TreeNode;

static TreeNode *tree_insert(TreeNode *root, int value) {
    if (root == NULL) {
        root = malloc(sizeof(*root));
        if (root) { root->value = value; root->left = root->right = NULL; }
        return root;
    }
    if (value < root->value) root->left = tree_insert(root->left, value);
    else if (value > root->value) root->right = tree_insert(root->right, value);
    return root;
}

static bool tree_contains(const TreeNode *root, int value) {
    while (root) {
        if (root->value == value) return true;
        root = value < root->value ? root->left : root->right;
    }
    return false;
}

static void tree_inorder(const TreeNode *root) {
    if (root == NULL) return;
    tree_inorder(root->left); printf("%d ", root->value); tree_inorder(root->right);
}

static size_t tree_height(const TreeNode *root) {
    if (root == NULL) return 0;
    size_t left = tree_height(root->left), right = tree_height(root->right);
    return 1 + (left > right ? left : right);
}

static void tree_free(TreeNode **root) {
    if (*root == NULL) return;
    tree_free(&(*root)->left); tree_free(&(*root)->right);
    free(*root); *root = NULL;
}

/* 09. Graph traversal, shortest paths, and disjoint sets. */
static void graph_bfs(const int *matrix, size_t vertices, size_t start) {
    bool *visited = calloc(vertices, sizeof(*visited));
    size_t *queue = malloc(vertices * sizeof(*queue));
    if (!visited || !queue || start >= vertices) { free(visited); free(queue); return; }
    size_t head = 0, tail = 0;
    visited[start] = true; queue[tail++] = start;
    while (head < tail) {
        size_t vertex = queue[head++]; printf("%zu ", vertex);
        for (size_t next = 0; next < vertices; ++next)
            if (matrix[vertex * vertices + next] && !visited[next]) {
                visited[next] = true; queue[tail++] = next;
            }
    }
    putchar('\n'); free(queue); free(visited);
}

typedef struct { size_t *parent; unsigned *rank; size_t count; } DisjointSet;

static bool dsu_init(DisjointSet *set, size_t count) {
    set->parent = count ? malloc(count * sizeof(*set->parent)) : NULL;
    set->rank = count ? calloc(count, sizeof(*set->rank)) : NULL;
    set->count = count;
    if (count && (!set->parent || !set->rank)) { free(set->parent); free(set->rank); return false; }
    for (size_t i = 0; i < count; ++i) set->parent[i] = i;
    return true;
}

static size_t dsu_find(DisjointSet *set, size_t item) {
    if (set->parent[item] != item) set->parent[item] = dsu_find(set, set->parent[item]);
    return set->parent[item];
}

static bool dsu_union(DisjointSet *set, size_t left, size_t right) {
    left = dsu_find(set, left); right = dsu_find(set, right);
    if (left == right) return false;
    if (set->rank[left] < set->rank[right]) { size_t temporary = left; left = right; right = temporary; }
    set->parent[right] = left;
    if (set->rank[left] == set->rank[right]) ++set->rank[left];
    return true;
}

static void dsu_destroy(DisjointSet *set) {
    free(set->parent); free(set->rank); set->parent = NULL; set->rank = NULL; set->count = 0;
}

/* 10. Dynamic programming. */
static int minimum_coins(const int *coins, size_t coin_count, int amount) {
    if (amount < 0) return -1;
    int *best = malloc(((size_t)amount + 1) * sizeof(*best));
    if (!best) return -1;
    for (int i = 0; i <= amount; ++i) best[i] = amount + 1;
    best[0] = 0;
    for (int value = 1; value <= amount; ++value)
        for (size_t i = 0; i < coin_count; ++i)
            if (coins[i] > 0 && coins[i] <= value && best[value - coins[i]] + 1 < best[value])
                best[value] = best[value - coins[i]] + 1;
    int answer = best[amount] > amount ? -1 : best[amount];
    free(best); return answer;
}

static size_t lcs_length(const char *left, const char *right) {
    size_t n = strlen(left), m = strlen(right);
    size_t *table = calloc((n + 1) * (m + 1), sizeof(*table));
    if (!table) return 0;
    for (size_t i = 1; i <= n; ++i)
        for (size_t j = 1; j <= m; ++j) {
            size_t at = i * (m + 1) + j;
            if (left[i - 1] == right[j - 1]) table[at] = table[(i - 1) * (m + 1) + j - 1] + 1;
            else {
                size_t above = table[(i - 1) * (m + 1) + j];
                size_t before = table[i * (m + 1) + j - 1];
                table[at] = above > before ? above : before;
            }
        }
    size_t answer = table[n * (m + 1) + m]; free(table); return answer;
}

static int knapsack_01(const int *weights, const int *values, size_t items, int capacity) {
    if (capacity < 0) return 0;
    int *best = calloc((size_t)capacity + 1, sizeof(*best));
    if (!best) return 0;
    for (size_t item = 0; item < items; ++item)
        for (int room = capacity; room >= weights[item]; --room) {
            int candidate = best[room - weights[item]] + values[item];
            if (candidate > best[room]) best[room] = candidate;
        }
    int answer = best[capacity]; free(best); return answer;
}

/* 11. Structures, function pointers, files, and simple applied examples. */
typedef struct { char name[64]; int marks[5]; size_t count; } Student;

static double student_average(const Student *student) {
    if (student->count == 0) return 0.0;
    long total = 0;
    for (size_t i = 0; i < student->count && i < ARRAY_LENGTH(student->marks); ++i)
        total += student->marks[i];
    return (double)total / student->count;
}

typedef struct { long long balance_cents; } Account;

static bool account_deposit(Account *account, long long cents) {
    if (!account || cents <= 0 || account->balance_cents > LLONG_MAX - cents) return false;
    account->balance_cents += cents; return true;
}

static bool account_withdraw(Account *account, long long cents) {
    if (!account || cents <= 0 || cents > account->balance_cents) return false;
    account->balance_cents -= cents; return true;
}

typedef int (*BinaryOperation)(int, int);
static int add_ints(int a, int b) { return a + b; }
static int subtract_ints(int a, int b) { return a - b; }
static int multiply_ints(int a, int b) { return a * b; }

static bool apply_operation(BinaryOperation operation, int a, int b, int *result) {
    if (!operation || !result) return false;
    *result = operation(a, b); return true;
}

static bool copy_file(const char *source_path, const char *destination_path) {
    FILE *source = fopen(source_path, "rb");
    if (!source) return false;
    FILE *destination = fopen(destination_path, "wb");
    if (!destination) { fclose(source); return false; }
    unsigned char buffer[4096];
    size_t count;
    bool success = true;
    while ((count = fread(buffer, 1, sizeof(buffer), source)) > 0)
        if (fwrite(buffer, 1, count, destination) != count) { success = false; break; }
    if (ferror(source)) success = false;
    if (fclose(source) != 0) success = false;
    if (fclose(destination) != 0) success = false;
    return success;
}

static void demo_basics(void) {
    printf("42 is %s; leap(2024)=%s; grade(86)=%c\n",
           is_even(42) ? "even" : "odd", leap_year(2024) ? "yes" : "no", grade_for(86));
    printf("triangle: %s; sum 1..100=%lld\n", triangle_kind(3, 4, 5), arithmetic_sum(1, 100));
}

static void demo_math(void) {
    printf("gcd(48,18)=%u; prime(97)=%s; F(40)=%llu\n",
           gcd_iterative(48, 18), is_prime(97) ? "yes" : "no", fibonacci(40));
    printf("binary(13)="); print_binary(13);
}

static void demo_arrays(void) {
    int values[] = {4, 0, 7, 2, 0, 9};
    move_zeroes(values, ARRAY_LENGTH(values));
    printf("zeroes moved:");
    for (size_t i = 0; i < ARRAY_LENGTH(values); ++i) printf(" %d", values[i]);
    printf("; sum=%lld\n", array_sum(values, ARRAY_LENGTH(values)));
}

static void demo_strings(void) {
    printf("relaxed palindrome=%s; unique window=%zu; anagram=%s\n",
           relaxed_palindrome("A man, a plan, a canal: Panama") ? "yes" : "no",
           longest_unique_substring("abrkaabcdefghijjxxx"),
           strings_anagram("listen", "silent") ? "yes" : "no");
}

static void demo_sorting(void) {
    int values[] = {8, 3, 1, 9, 4, 3};
    quick_sort(values, ARRAY_LENGTH(values));
    for (size_t i = 0; i < ARRAY_LENGTH(values); ++i) printf("%d%c", values[i], i + 1 == ARRAY_LENGTH(values) ? '\n' : ' ');
}

static void demo_structures(void) {
    IntStack stack;
    if (!stack_init(&stack, 4)) return;
    stack_push(&stack, 10); stack_push(&stack, 20);
    int item = 0;
    if (stack_pop(&stack, &item)) printf("stack pop=%d\n", item);
    free(stack.items);
    printf("LCS(stone,longest)=%zu; coins=%d\n", lcs_length("stone", "longest"),
           minimum_coins((int[]){1, 5, 7}, 3, 11));
}

/* 12. Practice questions. Each problem includes implementation and testing work. */
typedef struct {
    const char *id;
    const char *topic;
    const char *level;
    const char *title;
    const char *task;
    const char *approach;
    const char *sample;
    const char *expected;
    const char *extension;
} PracticeQuestion;

static const PracticeQuestion PRACTICE_QUESTIONS[] = {
    {
        "C-001",
        "Basics",
        "Easy",
        "Implement: Classify a number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: if-else chain",
        "-8",
        "negative",
        "Then try: Add zero and positive cases."
    },
    {
        "C-002",
        "Basics",
        "Easy",
        "Test and refine: Classify a number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: if-else chain",
        "Start with -8; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Add zero and positive cases."
    },
    {
        "C-003",
        "Basics",
        "Easy",
        "Implement: Classify a number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sign arithmetic",
        "-8",
        "negative",
        "Then try: Add zero and positive cases."
    },
    {
        "C-004",
        "Basics",
        "Easy",
        "Test and refine: Classify a number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sign arithmetic",
        "Start with -8; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Add zero and positive cases."
    },
    {
        "C-005",
        "Basics",
        "Easy",
        "Implement: Leap year",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: divisibility rules",
        "2000",
        "true",
        "Then try: Check 1900 and 2024."
    },
    {
        "C-006",
        "Basics",
        "Easy",
        "Test and refine: Leap year",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: divisibility rules",
        "Start with 2000; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Check 1900 and 2024."
    },
    {
        "C-007",
        "Basics",
        "Easy",
        "Implement: Leap year",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: helper predicate",
        "2000",
        "true",
        "Then try: Check 1900 and 2024."
    },
    {
        "C-008",
        "Basics",
        "Easy",
        "Test and refine: Leap year",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: helper predicate",
        "Start with 2000; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Check 1900 and 2024."
    },
    {
        "C-009",
        "Basics",
        "Easy",
        "Implement: Triangle classification",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: ordered conditions",
        "3 3 5",
        "isosceles",
        "Then try: Reject impossible side lengths."
    },
    {
        "C-010",
        "Basics",
        "Easy",
        "Test and refine: Triangle classification",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: ordered conditions",
        "Start with 3 3 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject impossible side lengths."
    },
    {
        "C-011",
        "Basics",
        "Easy",
        "Implement: Triangle classification",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort the three sides",
        "3 3 5",
        "isosceles",
        "Then try: Reject impossible side lengths."
    },
    {
        "C-012",
        "Basics",
        "Easy",
        "Test and refine: Triangle classification",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort the three sides",
        "Start with 3 3 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject impossible side lengths."
    },
    {
        "C-013",
        "Basics",
        "Easy",
        "Implement: Grade report",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: if-else ladder",
        "84",
        "B",
        "Then try: Define boundary behavior at 40, 60, 70, 80, and 90."
    },
    {
        "C-014",
        "Basics",
        "Easy",
        "Test and refine: Grade report",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: if-else ladder",
        "Start with 84; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define boundary behavior at 40, 60, 70, 80, and 90."
    },
    {
        "C-015",
        "Basics",
        "Easy",
        "Implement: Grade report",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: threshold search",
        "84",
        "B",
        "Then try: Define boundary behavior at 40, 60, 70, 80, and 90."
    },
    {
        "C-016",
        "Basics",
        "Easy",
        "Test and refine: Grade report",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: threshold search",
        "Start with 84; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define boundary behavior at 40, 60, 70, 80, and 90."
    },
    {
        "C-017",
        "Basics",
        "Easy",
        "Implement: Electricity bill",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: unit-by-unit loop",
        "120",
        "tiered total",
        "Then try: Use rates 5, 7, and 10 cents per unit across stated tiers."
    },
    {
        "C-018",
        "Basics",
        "Easy",
        "Test and refine: Electricity bill",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: unit-by-unit loop",
        "Start with 120; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use rates 5, 7, and 10 cents per unit across stated tiers."
    },
    {
        "C-019",
        "Basics",
        "Easy",
        "Implement: Electricity bill",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: cumulative tier formula",
        "120",
        "tiered total",
        "Then try: Use rates 5, 7, and 10 cents per unit across stated tiers."
    },
    {
        "C-020",
        "Basics",
        "Easy",
        "Test and refine: Electricity bill",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: cumulative tier formula",
        "Start with 120; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use rates 5, 7, and 10 cents per unit across stated tiers."
    },
    {
        "C-021",
        "Basics",
        "Easy",
        "Implement: Convert seconds",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: repeated division",
        "3661",
        "1 1 1",
        "Then try: Reject negative duration."
    },
    {
        "C-022",
        "Basics",
        "Easy",
        "Test and refine: Convert seconds",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: repeated division",
        "Start with 3661; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject negative duration."
    },
    {
        "C-023",
        "Basics",
        "Easy",
        "Implement: Convert seconds",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: quotient and remainder",
        "3661",
        "1 1 1",
        "Then try: Reject negative duration."
    },
    {
        "C-024",
        "Basics",
        "Easy",
        "Test and refine: Convert seconds",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: quotient and remainder",
        "Start with 3661; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject negative duration."
    },
    {
        "C-025",
        "Basics",
        "Easy",
        "Implement: Swap without helper",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: temporary variable",
        "4 9",
        "9 4",
        "Then try: Compare temporary, arithmetic, and XOR swaps."
    },
    {
        "C-026",
        "Basics",
        "Easy",
        "Test and refine: Swap without helper",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: temporary variable",
        "Start with 4 9; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Compare temporary, arithmetic, and XOR swaps."
    },
    {
        "C-027",
        "Basics",
        "Easy",
        "Implement: Swap without helper",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: structured binding with std::swap",
        "4 9",
        "9 4",
        "Then try: Compare temporary, arithmetic, and XOR swaps."
    },
    {
        "C-028",
        "Basics",
        "Easy",
        "Test and refine: Swap without helper",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: structured binding with std::swap",
        "Start with 4 9; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Compare temporary, arithmetic, and XOR swaps."
    },
    {
        "C-029",
        "Basics",
        "Medium",
        "Implement: Calendar weekday",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: count days from epoch",
        "2024 1 1",
        "Monday",
        "Then try: Validate month length and leap February."
    },
    {
        "C-030",
        "Basics",
        "Medium",
        "Test and refine: Calendar weekday",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: count days from epoch",
        "Start with 2024 1 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate month length and leap February."
    },
    {
        "C-031",
        "Basics",
        "Medium",
        "Implement: Calendar weekday",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Zeller congruence",
        "2024 1 1",
        "Monday",
        "Then try: Validate month length and leap February."
    },
    {
        "C-032",
        "Basics",
        "Medium",
        "Test and refine: Calendar weekday",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Zeller congruence",
        "Start with 2024 1 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate month length and leap February."
    },
    {
        "C-033",
        "Basics",
        "Medium",
        "Implement: Quadratic roots",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: direct discriminant cases",
        "1 -3 2",
        "1 2",
        "Then try: Handle linear and complex cases in a documented way."
    },
    {
        "C-034",
        "Basics",
        "Medium",
        "Test and refine: Quadratic roots",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: direct discriminant cases",
        "Start with 1 -3 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle linear and complex cases in a documented way."
    },
    {
        "C-035",
        "Basics",
        "Medium",
        "Implement: Quadratic roots",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stable q-formula",
        "1 -3 2",
        "1 2",
        "Then try: Handle linear and complex cases in a documented way."
    },
    {
        "C-036",
        "Basics",
        "Medium",
        "Test and refine: Quadratic roots",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stable q-formula",
        "Start with 1 -3 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle linear and complex cases in a documented way."
    },
    {
        "C-037",
        "Basics",
        "Easy",
        "Implement: Menu calculator",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: switch statement",
        "8 / 2",
        "4",
        "Then try: Return no value for invalid operator or zero divisor."
    },
    {
        "C-038",
        "Basics",
        "Easy",
        "Test and refine: Menu calculator",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: switch statement",
        "Start with 8 / 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return no value for invalid operator or zero divisor."
    },
    {
        "C-039",
        "Basics",
        "Easy",
        "Implement: Menu calculator",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: operation dispatch map",
        "8 / 2",
        "4",
        "Then try: Return no value for invalid operator or zero divisor."
    },
    {
        "C-040",
        "Basics",
        "Easy",
        "Test and refine: Menu calculator",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: operation dispatch map",
        "Start with 8 / 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return no value for invalid operator or zero divisor."
    },
    {
        "C-041",
        "Math",
        "Easy",
        "Implement: Prime test",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: test every divisor",
        "97",
        "true",
        "Then try: Handle values below two."
    },
    {
        "C-042",
        "Math",
        "Easy",
        "Test and refine: Prime test",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: test every divisor",
        "Start with 97; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle values below two."
    },
    {
        "C-043",
        "Math",
        "Easy",
        "Implement: Prime test",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: test odd divisors through sqrt",
        "97",
        "true",
        "Then try: Handle values below two."
    },
    {
        "C-044",
        "Math",
        "Easy",
        "Test and refine: Prime test",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: test odd divisors through sqrt",
        "Start with 97; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle values below two."
    },
    {
        "C-045",
        "Math",
        "Easy",
        "Implement: GCD",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: repeated subtraction",
        "48 18",
        "6",
        "Then try: Support zero arguments."
    },
    {
        "C-046",
        "Math",
        "Easy",
        "Test and refine: GCD",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: repeated subtraction",
        "Start with 48 18; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support zero arguments."
    },
    {
        "C-047",
        "Math",
        "Easy",
        "Implement: GCD",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Euclid remainder",
        "48 18",
        "6",
        "Then try: Support zero arguments."
    },
    {
        "C-048",
        "Math",
        "Easy",
        "Test and refine: GCD",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Euclid remainder",
        "Start with 48 18; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support zero arguments."
    },
    {
        "C-049",
        "Math",
        "Easy",
        "Implement: LCM",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: factor pairs",
        "12 18",
        "36",
        "Then try: Avoid overflow before multiplication."
    },
    {
        "C-050",
        "Math",
        "Easy",
        "Test and refine: LCM",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: factor pairs",
        "Start with 12 18; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid overflow before multiplication."
    },
    {
        "C-051",
        "Math",
        "Easy",
        "Implement: LCM",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: divide by gcd first",
        "12 18",
        "36",
        "Then try: Avoid overflow before multiplication."
    },
    {
        "C-052",
        "Math",
        "Easy",
        "Test and refine: LCM",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: divide by gcd first",
        "Start with 12 18; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid overflow before multiplication."
    },
    {
        "C-053",
        "Math",
        "Easy",
        "Implement: Factorial",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive definition",
        "5",
        "120",
        "Then try: Report overflow rather than wrapping."
    },
    {
        "C-054",
        "Math",
        "Easy",
        "Test and refine: Factorial",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive definition",
        "Start with 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Report overflow rather than wrapping."
    },
    {
        "C-055",
        "Math",
        "Easy",
        "Implement: Factorial",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: checked iterative product",
        "5",
        "120",
        "Then try: Report overflow rather than wrapping."
    },
    {
        "C-056",
        "Math",
        "Easy",
        "Test and refine: Factorial",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: checked iterative product",
        "Start with 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Report overflow rather than wrapping."
    },
    {
        "C-057",
        "Math",
        "Easy",
        "Implement: Fibonacci term",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: plain recursion",
        "10",
        "55",
        "Then try: Explain overflow limits in the API contract."
    },
    {
        "C-058",
        "Math",
        "Easy",
        "Test and refine: Fibonacci term",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: plain recursion",
        "Start with 10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Explain overflow limits in the API contract."
    },
    {
        "C-059",
        "Math",
        "Easy",
        "Implement: Fibonacci term",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: iterative two-value state",
        "10",
        "55",
        "Then try: Explain overflow limits in the API contract."
    },
    {
        "C-060",
        "Math",
        "Easy",
        "Test and refine: Fibonacci term",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: iterative two-value state",
        "Start with 10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Explain overflow limits in the API contract."
    },
    {
        "C-061",
        "Math",
        "Easy",
        "Implement: Armstrong number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: string digit traversal",
        "153",
        "true",
        "Then try: Count digits before summing powers."
    },
    {
        "C-062",
        "Math",
        "Easy",
        "Test and refine: Armstrong number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: string digit traversal",
        "Start with 153; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Count digits before summing powers."
    },
    {
        "C-063",
        "Math",
        "Easy",
        "Implement: Armstrong number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: numeric digit extraction",
        "153",
        "true",
        "Then try: Count digits before summing powers."
    },
    {
        "C-064",
        "Math",
        "Easy",
        "Test and refine: Armstrong number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: numeric digit extraction",
        "Start with 153; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Count digits before summing powers."
    },
    {
        "C-065",
        "Math",
        "Easy",
        "Implement: Perfect number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: enumerate all smaller divisors",
        "28",
        "true",
        "Then try: Exclude the number itself from proper divisors."
    },
    {
        "C-066",
        "Math",
        "Easy",
        "Test and refine: Perfect number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: enumerate all smaller divisors",
        "Start with 28; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Exclude the number itself from proper divisors."
    },
    {
        "C-067",
        "Math",
        "Easy",
        "Implement: Perfect number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: paired divisor scan",
        "28",
        "true",
        "Then try: Exclude the number itself from proper divisors."
    },
    {
        "C-068",
        "Math",
        "Easy",
        "Test and refine: Perfect number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: paired divisor scan",
        "Start with 28; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Exclude the number itself from proper divisors."
    },
    {
        "C-069",
        "Math",
        "Easy",
        "Implement: Decimal to binary",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: repeated division",
        "13",
        "1101",
        "Then try: Represent zero correctly."
    },
    {
        "C-070",
        "Math",
        "Easy",
        "Test and refine: Decimal to binary",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: repeated division",
        "Start with 13; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Represent zero correctly."
    },
    {
        "C-071",
        "Math",
        "Easy",
        "Implement: Decimal to binary",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: bit extraction",
        "13",
        "1101",
        "Then try: Represent zero correctly."
    },
    {
        "C-072",
        "Math",
        "Easy",
        "Test and refine: Decimal to binary",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: bit extraction",
        "Start with 13; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Represent zero correctly."
    },
    {
        "C-073",
        "Math",
        "Medium",
        "Implement: Pascal row",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: build all preceding rows",
        "4",
        "1 4 6 4 1",
        "Then try: Avoid floating-point binomial coefficients."
    },
    {
        "C-074",
        "Math",
        "Medium",
        "Test and refine: Pascal row",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: build all preceding rows",
        "Start with 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid floating-point binomial coefficients."
    },
    {
        "C-075",
        "Math",
        "Medium",
        "Implement: Pascal row",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: update a single row in place",
        "4",
        "1 4 6 4 1",
        "Then try: Avoid floating-point binomial coefficients."
    },
    {
        "C-076",
        "Math",
        "Medium",
        "Test and refine: Pascal row",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: update a single row in place",
        "Start with 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid floating-point binomial coefficients."
    },
    {
        "C-077",
        "Math",
        "Medium",
        "Implement: Count trailing zeroes",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: count factors of five",
        "100",
        "24",
        "Then try: Do not construct n factorial."
    },
    {
        "C-078",
        "Math",
        "Medium",
        "Test and refine: Count trailing zeroes",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: count factors of five",
        "Start with 100; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not construct n factorial."
    },
    {
        "C-079",
        "Math",
        "Medium",
        "Implement: Count trailing zeroes",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sum powers of five",
        "100",
        "24",
        "Then try: Do not construct n factorial."
    },
    {
        "C-080",
        "Math",
        "Medium",
        "Test and refine: Count trailing zeroes",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sum powers of five",
        "Start with 100; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not construct n factorial."
    },
    {
        "C-081",
        "Strings",
        "Easy",
        "Implement: Palindrome",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: reverse and compare",
        "level",
        "true",
        "Then try: Decide whether whitespace is significant."
    },
    {
        "C-082",
        "Strings",
        "Easy",
        "Test and refine: Palindrome",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: reverse and compare",
        "Start with level; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Decide whether whitespace is significant."
    },
    {
        "C-083",
        "Strings",
        "Easy",
        "Implement: Palindrome",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: two pointers",
        "level",
        "true",
        "Then try: Decide whether whitespace is significant."
    },
    {
        "C-084",
        "Strings",
        "Easy",
        "Test and refine: Palindrome",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: two pointers",
        "Start with level; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Decide whether whitespace is significant."
    },
    {
        "C-085",
        "Strings",
        "Easy",
        "Implement: Case-insensitive palindrome",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: normalize then reverse",
        "A man, a plan, a canal: Panama",
        "true",
        "Then try: Ignore punctuation and spaces."
    },
    {
        "C-086",
        "Strings",
        "Easy",
        "Test and refine: Case-insensitive palindrome",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: normalize then reverse",
        "Start with A man, a plan, a canal: Panama; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Ignore punctuation and spaces."
    },
    {
        "C-087",
        "Strings",
        "Easy",
        "Implement: Case-insensitive palindrome",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: two filtered pointers",
        "A man, a plan, a canal: Panama",
        "true",
        "Then try: Ignore punctuation and spaces."
    },
    {
        "C-088",
        "Strings",
        "Easy",
        "Test and refine: Case-insensitive palindrome",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: two filtered pointers",
        "Start with A man, a plan, a canal: Panama; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Ignore punctuation and spaces."
    },
    {
        "C-089",
        "Strings",
        "Easy",
        "Implement: Anagram check",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort copies",
        "listen silent",
        "true",
        "Then try: Support repeated characters."
    },
    {
        "C-090",
        "Strings",
        "Easy",
        "Test and refine: Anagram check",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort copies",
        "Start with listen silent; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support repeated characters."
    },
    {
        "C-091",
        "Strings",
        "Easy",
        "Implement: Anagram check",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: frequency table",
        "listen silent",
        "true",
        "Then try: Support repeated characters."
    },
    {
        "C-092",
        "Strings",
        "Easy",
        "Test and refine: Anagram check",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: frequency table",
        "Start with listen silent; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support repeated characters."
    },
    {
        "C-093",
        "Strings",
        "Easy",
        "Implement: First unique character",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: nested scan",
        "swiss",
        "w",
        "Then try: Return empty when no unique character exists."
    },
    {
        "C-094",
        "Strings",
        "Easy",
        "Test and refine: First unique character",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: nested scan",
        "Start with swiss; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty when no unique character exists."
    },
    {
        "C-095",
        "Strings",
        "Easy",
        "Implement: First unique character",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: count then scan",
        "swiss",
        "w",
        "Then try: Return empty when no unique character exists."
    },
    {
        "C-096",
        "Strings",
        "Easy",
        "Test and refine: First unique character",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: count then scan",
        "Start with swiss; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty when no unique character exists."
    },
    {
        "C-097",
        "Strings",
        "Easy",
        "Implement: Reverse words",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: tokenize and reverse",
        "one two three",
        "three two one",
        "Then try: Collapse repeated whitespace."
    },
    {
        "C-098",
        "Strings",
        "Easy",
        "Test and refine: Reverse words",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: tokenize and reverse",
        "Start with one two three; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Collapse repeated whitespace."
    },
    {
        "C-099",
        "Strings",
        "Easy",
        "Implement: Reverse words",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: reverse ranges in place",
        "one two three",
        "three two one",
        "Then try: Collapse repeated whitespace."
    },
    {
        "C-100",
        "Strings",
        "Easy",
        "Test and refine: Reverse words",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: reverse ranges in place",
        "Start with one two three; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Collapse repeated whitespace."
    },
    {
        "C-101",
        "Strings",
        "Medium",
        "Implement: Run-length encoding",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: scan each run",
        "aaabbc",
        "a3b2c1",
        "Then try: Preserve a run count of one or omit it consistently."
    },
    {
        "C-102",
        "Strings",
        "Medium",
        "Test and refine: Run-length encoding",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: scan each run",
        "Start with aaabbc; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve a run count of one or omit it consistently."
    },
    {
        "C-103",
        "Strings",
        "Medium",
        "Implement: Run-length encoding",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stream output during scan",
        "aaabbc",
        "a3b2c1",
        "Then try: Preserve a run count of one or omit it consistently."
    },
    {
        "C-104",
        "Strings",
        "Medium",
        "Test and refine: Run-length encoding",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stream output during scan",
        "Start with aaabbc; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve a run count of one or omit it consistently."
    },
    {
        "C-105",
        "Strings",
        "Medium",
        "Implement: Longest unique substring",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: enumerate substrings",
        "abcabcbb",
        "3",
        "Then try: Return zero for empty input."
    },
    {
        "C-106",
        "Strings",
        "Medium",
        "Test and refine: Longest unique substring",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: enumerate substrings",
        "Start with abcabcbb; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return zero for empty input."
    },
    {
        "C-107",
        "Strings",
        "Medium",
        "Implement: Longest unique substring",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sliding window with last positions",
        "abcabcbb",
        "3",
        "Then try: Return zero for empty input."
    },
    {
        "C-108",
        "Strings",
        "Medium",
        "Test and refine: Longest unique substring",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sliding window with last positions",
        "Start with abcabcbb; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return zero for empty input."
    },
    {
        "C-109",
        "Strings",
        "Easy",
        "Implement: String rotation",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: try every offset",
        "waterbottle erbottlewat",
        "true",
        "Then try: Require equal lengths."
    },
    {
        "C-110",
        "Strings",
        "Easy",
        "Test and refine: String rotation",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: try every offset",
        "Start with waterbottle erbottlewat; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Require equal lengths."
    },
    {
        "C-111",
        "Strings",
        "Easy",
        "Implement: String rotation",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: search b inside a+a",
        "waterbottle erbottlewat",
        "true",
        "Then try: Require equal lengths."
    },
    {
        "C-112",
        "Strings",
        "Easy",
        "Test and refine: String rotation",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: search b inside a+a",
        "Start with waterbottle erbottlewat; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Require equal lengths."
    },
    {
        "C-113",
        "Strings",
        "Easy",
        "Implement: Common prefix",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: shrink against each word",
        "flower flow flight",
        "fl",
        "Then try: Handle empty input and an empty member."
    },
    {
        "C-114",
        "Strings",
        "Easy",
        "Test and refine: Common prefix",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: shrink against each word",
        "Start with flower flow flight; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle empty input and an empty member."
    },
    {
        "C-115",
        "Strings",
        "Easy",
        "Implement: Common prefix",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort then compare endpoints",
        "flower flow flight",
        "fl",
        "Then try: Handle empty input and an empty member."
    },
    {
        "C-116",
        "Strings",
        "Easy",
        "Test and refine: Common prefix",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort then compare endpoints",
        "Start with flower flow flight; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle empty input and an empty member."
    },
    {
        "C-117",
        "Strings",
        "Medium",
        "Implement: Substring search",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: check every start",
        "aaaa aa",
        "0 1 2",
        "Then try: Define empty-pattern behavior."
    },
    {
        "C-118",
        "Strings",
        "Medium",
        "Test and refine: Substring search",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: check every start",
        "Start with aaaa aa; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define empty-pattern behavior."
    },
    {
        "C-119",
        "Strings",
        "Medium",
        "Implement: Substring search",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: KMP prefix table",
        "aaaa aa",
        "0 1 2",
        "Then try: Define empty-pattern behavior."
    },
    {
        "C-120",
        "Strings",
        "Medium",
        "Test and refine: Substring search",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: KMP prefix table",
        "Start with aaaa aa; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define empty-pattern behavior."
    },
    {
        "C-121",
        "Strings",
        "Easy",
        "Implement: Balanced brackets",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: repeated erase adjacent pairs",
        "{[()]}",
        "true",
        "Then try: Reject mismatched bracket types."
    },
    {
        "C-122",
        "Strings",
        "Easy",
        "Test and refine: Balanced brackets",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: repeated erase adjacent pairs",
        "Start with {[()]}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject mismatched bracket types."
    },
    {
        "C-123",
        "Strings",
        "Easy",
        "Implement: Balanced brackets",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stack expected closers",
        "{[()]}",
        "true",
        "Then try: Reject mismatched bracket types."
    },
    {
        "C-124",
        "Strings",
        "Easy",
        "Test and refine: Balanced brackets",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stack expected closers",
        "Start with {[()]}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject mismatched bracket types."
    },
    {
        "C-125",
        "Arrays",
        "Easy",
        "Implement: Second distinct maximum",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort unique copy",
        "5 5 2 9",
        "5",
        "Then try: Return empty with fewer than two distinct values."
    },
    {
        "C-126",
        "Arrays",
        "Easy",
        "Test and refine: Second distinct maximum",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort unique copy",
        "Start with 5 5 2 9; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty with fewer than two distinct values."
    },
    {
        "C-127",
        "Arrays",
        "Easy",
        "Implement: Second distinct maximum",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: track two candidates",
        "5 5 2 9",
        "5",
        "Then try: Return empty with fewer than two distinct values."
    },
    {
        "C-128",
        "Arrays",
        "Easy",
        "Test and refine: Second distinct maximum",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: track two candidates",
        "Start with 5 5 2 9; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty with fewer than two distinct values."
    },
    {
        "C-129",
        "Arrays",
        "Easy",
        "Implement: Move zeroes",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stable partition",
        "0 1 0 3 12",
        "1 3 12 0 0",
        "Then try: Preserve nonzero relative order."
    },
    {
        "C-130",
        "Arrays",
        "Easy",
        "Test and refine: Move zeroes",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stable partition",
        "Start with 0 1 0 3 12; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve nonzero relative order."
    },
    {
        "C-131",
        "Arrays",
        "Easy",
        "Implement: Move zeroes",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: write index then fill tail",
        "0 1 0 3 12",
        "1 3 12 0 0",
        "Then try: Preserve nonzero relative order."
    },
    {
        "C-132",
        "Arrays",
        "Easy",
        "Test and refine: Move zeroes",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: write index then fill tail",
        "Start with 0 1 0 3 12; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve nonzero relative order."
    },
    {
        "C-133",
        "Arrays",
        "Easy",
        "Implement: Rotate array",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: temporary buffer",
        "1 2 3 4 5; k=2",
        "4 5 1 2 3",
        "Then try: Handle empty vector and k larger than size."
    },
    {
        "C-134",
        "Arrays",
        "Easy",
        "Test and refine: Rotate array",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: temporary buffer",
        "Start with 1 2 3 4 5; k=2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle empty vector and k larger than size."
    },
    {
        "C-135",
        "Arrays",
        "Easy",
        "Implement: Rotate array",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: three reversals",
        "1 2 3 4 5; k=2",
        "4 5 1 2 3",
        "Then try: Handle empty vector and k larger than size."
    },
    {
        "C-136",
        "Arrays",
        "Easy",
        "Test and refine: Rotate array",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: three reversals",
        "Start with 1 2 3 4 5; k=2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle empty vector and k larger than size."
    },
    {
        "C-137",
        "Arrays",
        "Easy",
        "Implement: Two sum",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: nested pairs",
        "2 7 11 15; 9",
        "indices 0 1",
        "Then try: Return indices and define duplicate handling."
    },
    {
        "C-138",
        "Arrays",
        "Easy",
        "Test and refine: Two sum",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: nested pairs",
        "Start with 2 7 11 15; 9; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return indices and define duplicate handling."
    },
    {
        "C-139",
        "Arrays",
        "Easy",
        "Implement: Two sum",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: hash complement lookup",
        "2 7 11 15; 9",
        "indices 0 1",
        "Then try: Return indices and define duplicate handling."
    },
    {
        "C-140",
        "Arrays",
        "Easy",
        "Test and refine: Two sum",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: hash complement lookup",
        "Start with 2 7 11 15; 9; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return indices and define duplicate handling."
    },
    {
        "C-141",
        "Arrays",
        "Medium",
        "Implement: Maximum subarray",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: enumerate all ranges",
        "-2 1 -3 4 -1 2 1 -5 4",
        "6",
        "Then try: Support all-negative input."
    },
    {
        "C-142",
        "Arrays",
        "Medium",
        "Test and refine: Maximum subarray",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: enumerate all ranges",
        "Start with -2 1 -3 4 -1 2 1 -5 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support all-negative input."
    },
    {
        "C-143",
        "Arrays",
        "Medium",
        "Implement: Maximum subarray",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Kadane state",
        "-2 1 -3 4 -1 2 1 -5 4",
        "6",
        "Then try: Support all-negative input."
    },
    {
        "C-144",
        "Arrays",
        "Medium",
        "Test and refine: Maximum subarray",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Kadane state",
        "Start with -2 1 -3 4 -1 2 1 -5 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support all-negative input."
    },
    {
        "C-145",
        "Arrays",
        "Medium",
        "Implement: Product except self",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: prefix and suffix arrays",
        "1 2 3 4",
        "24 12 8 6",
        "Then try: Do not divide by elements."
    },
    {
        "C-146",
        "Arrays",
        "Medium",
        "Test and refine: Product except self",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: prefix and suffix arrays",
        "Start with 1 2 3 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not divide by elements."
    },
    {
        "C-147",
        "Arrays",
        "Medium",
        "Implement: Product except self",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: one result buffer with two passes",
        "1 2 3 4",
        "24 12 8 6",
        "Then try: Do not divide by elements."
    },
    {
        "C-148",
        "Arrays",
        "Medium",
        "Test and refine: Product except self",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: one result buffer with two passes",
        "Start with 1 2 3 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not divide by elements."
    },
    {
        "C-149",
        "Arrays",
        "Easy",
        "Implement: Merge sorted vectors",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: append then sort",
        "1 3 5; 2 4 6",
        "1 2 3 4 5 6",
        "Then try: Keep O(n+m) time."
    },
    {
        "C-150",
        "Arrays",
        "Easy",
        "Test and refine: Merge sorted vectors",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: append then sort",
        "Start with 1 3 5; 2 4 6; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Keep O(n+m) time."
    },
    {
        "C-151",
        "Arrays",
        "Easy",
        "Implement: Merge sorted vectors",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: two pointers",
        "1 3 5; 2 4 6",
        "1 2 3 4 5 6",
        "Then try: Keep O(n+m) time."
    },
    {
        "C-152",
        "Arrays",
        "Easy",
        "Test and refine: Merge sorted vectors",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: two pointers",
        "Start with 1 3 5; 2 4 6; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Keep O(n+m) time."
    },
    {
        "C-153",
        "Arrays",
        "Medium",
        "Implement: Majority element",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: frequency map",
        "2 2 1 2 3 2 2",
        "2",
        "Then try: Verify candidate occurs more than n/2 times."
    },
    {
        "C-154",
        "Arrays",
        "Medium",
        "Test and refine: Majority element",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: frequency map",
        "Start with 2 2 1 2 3 2 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Verify candidate occurs more than n/2 times."
    },
    {
        "C-155",
        "Arrays",
        "Medium",
        "Implement: Majority element",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Boyer-Moore vote then verify",
        "2 2 1 2 3 2 2",
        "2",
        "Then try: Verify candidate occurs more than n/2 times."
    },
    {
        "C-156",
        "Arrays",
        "Medium",
        "Test and refine: Majority element",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Boyer-Moore vote then verify",
        "Start with 2 2 1 2 3 2 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Verify candidate occurs more than n/2 times."
    },
    {
        "C-157",
        "Arrays",
        "Easy",
        "Implement: Longest increasing run",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: compare every subrange",
        "1 2 3 2 4 5",
        "3",
        "Then try: Run is contiguous."
    },
    {
        "C-158",
        "Arrays",
        "Easy",
        "Test and refine: Longest increasing run",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: compare every subrange",
        "Start with 1 2 3 2 4 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Run is contiguous."
    },
    {
        "C-159",
        "Arrays",
        "Easy",
        "Implement: Longest increasing run",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: single forward scan",
        "1 2 3 2 4 5",
        "3",
        "Then try: Run is contiguous."
    },
    {
        "C-160",
        "Arrays",
        "Easy",
        "Test and refine: Longest increasing run",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: single forward scan",
        "Start with 1 2 3 2 4 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Run is contiguous."
    },
    {
        "C-161",
        "Arrays",
        "Easy",
        "Implement: Missing number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort and locate gap",
        "3 0 1",
        "2",
        "Then try: Input holds unique values from [0,n]."
    },
    {
        "C-162",
        "Arrays",
        "Easy",
        "Test and refine: Missing number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort and locate gap",
        "Start with 3 0 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Input holds unique values from [0,n]."
    },
    {
        "C-163",
        "Arrays",
        "Easy",
        "Implement: Missing number",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: XOR or arithmetic sum",
        "3 0 1",
        "2",
        "Then try: Input holds unique values from [0,n]."
    },
    {
        "C-164",
        "Arrays",
        "Easy",
        "Test and refine: Missing number",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: XOR or arithmetic sum",
        "Start with 3 0 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Input holds unique values from [0,n]."
    },
    {
        "C-165",
        "Arrays",
        "Easy",
        "Implement: Matrix transpose",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: nested copy loops",
        "1 2 / 3 4",
        "1 3 / 2 4",
        "Then try: Validate rectangular dimensions."
    },
    {
        "C-166",
        "Arrays",
        "Easy",
        "Test and refine: Matrix transpose",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: nested copy loops",
        "Start with 1 2 / 3 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate rectangular dimensions."
    },
    {
        "C-167",
        "Arrays",
        "Easy",
        "Implement: Matrix transpose",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: allocate output by dimensions",
        "1 2 / 3 4",
        "1 3 / 2 4",
        "Then try: Validate rectangular dimensions."
    },
    {
        "C-168",
        "Arrays",
        "Easy",
        "Test and refine: Matrix transpose",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: allocate output by dimensions",
        "Start with 1 2 / 3 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate rectangular dimensions."
    },
    {
        "C-169",
        "Arrays",
        "Medium",
        "Implement: Spiral matrix",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: visited-direction walk",
        "1 2 3 / 4 5 6",
        "1 2 3 6 5 4",
        "Then try: Support one-row and one-column matrices."
    },
    {
        "C-170",
        "Arrays",
        "Medium",
        "Test and refine: Spiral matrix",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: visited-direction walk",
        "Start with 1 2 3 / 4 5 6; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support one-row and one-column matrices."
    },
    {
        "C-171",
        "Arrays",
        "Medium",
        "Implement: Spiral matrix",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: four shrinking boundaries",
        "1 2 3 / 4 5 6",
        "1 2 3 6 5 4",
        "Then try: Support one-row and one-column matrices."
    },
    {
        "C-172",
        "Arrays",
        "Medium",
        "Test and refine: Spiral matrix",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: four shrinking boundaries",
        "Start with 1 2 3 / 4 5 6; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Support one-row and one-column matrices."
    },
    {
        "C-173",
        "Arrays",
        "Easy",
        "Implement: Set intersection",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: frequency map",
        "1 2 2 3; 2 2 4",
        "2 2",
        "Then try: Define whether duplicate multiplicity is preserved."
    },
    {
        "C-174",
        "Arrays",
        "Easy",
        "Test and refine: Set intersection",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: frequency map",
        "Start with 1 2 2 3; 2 2 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define whether duplicate multiplicity is preserved."
    },
    {
        "C-175",
        "Arrays",
        "Easy",
        "Implement: Set intersection",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort and two pointers",
        "1 2 2 3; 2 2 4",
        "2 2",
        "Then try: Define whether duplicate multiplicity is preserved."
    },
    {
        "C-176",
        "Arrays",
        "Easy",
        "Test and refine: Set intersection",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort and two pointers",
        "Start with 1 2 2 3; 2 2 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define whether duplicate multiplicity is preserved."
    },
    {
        "C-177",
        "Arrays",
        "Easy",
        "Implement: Best stock trade",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: try every pair",
        "7 1 5 3 6 4",
        "5",
        "Then try: One buy then one later sell."
    },
    {
        "C-178",
        "Arrays",
        "Easy",
        "Test and refine: Best stock trade",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: try every pair",
        "Start with 7 1 5 3 6 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: One buy then one later sell."
    },
    {
        "C-179",
        "Arrays",
        "Easy",
        "Implement: Best stock trade",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: track minimum prefix price",
        "7 1 5 3 6 4",
        "5",
        "Then try: One buy then one later sell."
    },
    {
        "C-180",
        "Arrays",
        "Easy",
        "Test and refine: Best stock trade",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: track minimum prefix price",
        "Start with 7 1 5 3 6 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: One buy then one later sell."
    },
    {
        "C-181",
        "Arrays",
        "Medium",
        "Implement: Equilibrium index",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sum both sides each index",
        "1 3 5 2 2",
        "2",
        "Then try: Use zero-based indexing and define first match."
    },
    {
        "C-182",
        "Arrays",
        "Medium",
        "Test and refine: Equilibrium index",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sum both sides each index",
        "Start with 1 3 5 2 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use zero-based indexing and define first match."
    },
    {
        "C-183",
        "Arrays",
        "Medium",
        "Implement: Equilibrium index",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: total sum and rolling left sum",
        "1 3 5 2 2",
        "2",
        "Then try: Use zero-based indexing and define first match."
    },
    {
        "C-184",
        "Arrays",
        "Medium",
        "Test and refine: Equilibrium index",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: total sum and rolling left sum",
        "Start with 1 3 5 2 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use zero-based indexing and define first match."
    },
    {
        "C-185",
        "Sorting",
        "Easy",
        "Implement: Bubble sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: basic adjacent passes",
        "5 1 4 2 8",
        "1 2 4 5 8",
        "Then try: Stop early when a pass makes no swap."
    },
    {
        "C-186",
        "Sorting",
        "Easy",
        "Test and refine: Bubble sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: basic adjacent passes",
        "Start with 5 1 4 2 8; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Stop early when a pass makes no swap."
    },
    {
        "C-187",
        "Sorting",
        "Easy",
        "Implement: Bubble sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: optimized shrinking boundary",
        "5 1 4 2 8",
        "1 2 4 5 8",
        "Then try: Stop early when a pass makes no swap."
    },
    {
        "C-188",
        "Sorting",
        "Easy",
        "Test and refine: Bubble sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: optimized shrinking boundary",
        "Start with 5 1 4 2 8; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Stop early when a pass makes no swap."
    },
    {
        "C-189",
        "Sorting",
        "Easy",
        "Implement: Insertion sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: shift larger items",
        "9 5 1 4 3",
        "1 3 4 5 9",
        "Then try: Preserve stability."
    },
    {
        "C-190",
        "Sorting",
        "Easy",
        "Test and refine: Insertion sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: shift larger items",
        "Start with 9 5 1 4 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve stability."
    },
    {
        "C-191",
        "Sorting",
        "Easy",
        "Implement: Insertion sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: binary-search insertion position",
        "9 5 1 4 3",
        "1 3 4 5 9",
        "Then try: Preserve stability."
    },
    {
        "C-192",
        "Sorting",
        "Easy",
        "Test and refine: Insertion sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: binary-search insertion position",
        "Start with 9 5 1 4 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve stability."
    },
    {
        "C-193",
        "Sorting",
        "Easy",
        "Implement: Selection sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: minimum selection",
        "64 25 12 22 11",
        "11 12 22 25 64",
        "Then try: Count swaps and comparisons."
    },
    {
        "C-194",
        "Sorting",
        "Easy",
        "Test and refine: Selection sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: minimum selection",
        "Start with 64 25 12 22 11; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Count swaps and comparisons."
    },
    {
        "C-195",
        "Sorting",
        "Easy",
        "Implement: Selection sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: maximum selection from the end",
        "64 25 12 22 11",
        "11 12 22 25 64",
        "Then try: Count swaps and comparisons."
    },
    {
        "C-196",
        "Sorting",
        "Easy",
        "Test and refine: Selection sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: maximum selection from the end",
        "Start with 64 25 12 22 11; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Count swaps and comparisons."
    },
    {
        "C-197",
        "Sorting",
        "Medium",
        "Implement: Merge sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive split and merge",
        "38 27 43 3 9 82 10",
        "3 9 10 27 38 43 82",
        "Then try: State auxiliary memory use."
    },
    {
        "C-198",
        "Sorting",
        "Medium",
        "Test and refine: Merge sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive split and merge",
        "Start with 38 27 43 3 9 82 10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: State auxiliary memory use."
    },
    {
        "C-199",
        "Sorting",
        "Medium",
        "Implement: Merge sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: bottom-up width-doubling merge",
        "38 27 43 3 9 82 10",
        "3 9 10 27 38 43 82",
        "Then try: State auxiliary memory use."
    },
    {
        "C-200",
        "Sorting",
        "Medium",
        "Test and refine: Merge sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: bottom-up width-doubling merge",
        "Start with 38 27 43 3 9 82 10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: State auxiliary memory use."
    },
    {
        "C-201",
        "Sorting",
        "Medium",
        "Implement: Quick sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Lomuto partition",
        "10 7 8 9 1 5",
        "1 5 7 8 9 10",
        "Then try: Discuss worst-case input."
    },
    {
        "C-202",
        "Sorting",
        "Medium",
        "Test and refine: Quick sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Lomuto partition",
        "Start with 10 7 8 9 1 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Discuss worst-case input."
    },
    {
        "C-203",
        "Sorting",
        "Medium",
        "Implement: Quick sort",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Hoare partition",
        "10 7 8 9 1 5",
        "1 5 7 8 9 10",
        "Then try: Discuss worst-case input."
    },
    {
        "C-204",
        "Sorting",
        "Medium",
        "Test and refine: Quick sort",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Hoare partition",
        "Start with 10 7 8 9 1 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Discuss worst-case input."
    },
    {
        "C-205",
        "Sorting",
        "Medium",
        "Implement: Dutch flag",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: count each color",
        "2 0 2 1 1 0",
        "0 0 1 1 2 2",
        "Then try: Reject values outside 0, 1, and 2."
    },
    {
        "C-206",
        "Sorting",
        "Medium",
        "Test and refine: Dutch flag",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: count each color",
        "Start with 2 0 2 1 1 0; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject values outside 0, 1, and 2."
    },
    {
        "C-207",
        "Sorting",
        "Medium",
        "Implement: Dutch flag",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: three pointers in one pass",
        "2 0 2 1 1 0",
        "0 0 1 1 2 2",
        "Then try: Reject values outside 0, 1, and 2."
    },
    {
        "C-208",
        "Sorting",
        "Medium",
        "Test and refine: Dutch flag",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: three pointers in one pass",
        "Start with 2 0 2 1 1 0; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject values outside 0, 1, and 2."
    },
    {
        "C-209",
        "Sorting",
        "Medium",
        "Implement: K largest values",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort full vector",
        "3 2 1 5 6 4; k=2",
        "6 5",
        "Then try: Specify output ordering."
    },
    {
        "C-210",
        "Sorting",
        "Medium",
        "Test and refine: K largest values",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort full vector",
        "Start with 3 2 1 5 6 4; k=2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Specify output ordering."
    },
    {
        "C-211",
        "Sorting",
        "Medium",
        "Implement: K largest values",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: size-k min heap",
        "3 2 1 5 6 4; k=2",
        "6 5",
        "Then try: Specify output ordering."
    },
    {
        "C-212",
        "Sorting",
        "Medium",
        "Test and refine: K largest values",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: size-k min heap",
        "Start with 3 2 1 5 6 4; k=2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Specify output ordering."
    },
    {
        "C-213",
        "Sorting",
        "Hard",
        "Implement: Merge k sorted lists",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: concatenate then sort",
        "[1,4],[2,5],[3,6]",
        "1 2 3 4 5 6",
        "Then try: Handle empty lists."
    },
    {
        "C-214",
        "Sorting",
        "Hard",
        "Test and refine: Merge k sorted lists",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: concatenate then sort",
        "Start with [1,4],[2,5],[3,6]; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle empty lists."
    },
    {
        "C-215",
        "Sorting",
        "Hard",
        "Implement: Merge k sorted lists",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: min heap of current heads",
        "[1,4],[2,5],[3,6]",
        "1 2 3 4 5 6",
        "Then try: Handle empty lists."
    },
    {
        "C-216",
        "Sorting",
        "Hard",
        "Test and refine: Merge k sorted lists",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: min heap of current heads",
        "Start with [1,4],[2,5],[3,6]; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle empty lists."
    },
    {
        "C-217",
        "Searching",
        "Easy",
        "Implement: Binary search",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive range",
        "1 3 5 7 9; 7",
        "3",
        "Then try: Input is sorted; avoid midpoint overflow."
    },
    {
        "C-218",
        "Searching",
        "Easy",
        "Test and refine: Binary search",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive range",
        "Start with 1 3 5 7 9; 7; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Input is sorted; avoid midpoint overflow."
    },
    {
        "C-219",
        "Searching",
        "Easy",
        "Implement: Binary search",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: iterative half-open interval",
        "1 3 5 7 9; 7",
        "3",
        "Then try: Input is sorted; avoid midpoint overflow."
    },
    {
        "C-220",
        "Searching",
        "Easy",
        "Test and refine: Binary search",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: iterative half-open interval",
        "Start with 1 3 5 7 9; 7; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Input is sorted; avoid midpoint overflow."
    },
    {
        "C-221",
        "Searching",
        "Easy",
        "Implement: First occurrence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: linear scan",
        "1 2 2 2 5; 2",
        "1",
        "Then try: Return the earliest matching index."
    },
    {
        "C-222",
        "Searching",
        "Easy",
        "Test and refine: First occurrence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: linear scan",
        "Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return the earliest matching index."
    },
    {
        "C-223",
        "Searching",
        "Easy",
        "Implement: First occurrence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: lower bound",
        "1 2 2 2 5; 2",
        "1",
        "Then try: Return the earliest matching index."
    },
    {
        "C-224",
        "Searching",
        "Easy",
        "Test and refine: First occurrence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: lower bound",
        "Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return the earliest matching index."
    },
    {
        "C-225",
        "Searching",
        "Easy",
        "Implement: Last occurrence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: linear scan from right",
        "1 2 2 2 5; 2",
        "3",
        "Then try: Return empty if target is absent."
    },
    {
        "C-226",
        "Searching",
        "Easy",
        "Test and refine: Last occurrence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: linear scan from right",
        "Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty if target is absent."
    },
    {
        "C-227",
        "Searching",
        "Easy",
        "Implement: Last occurrence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: upper bound minus one",
        "1 2 2 2 5; 2",
        "3",
        "Then try: Return empty if target is absent."
    },
    {
        "C-228",
        "Searching",
        "Easy",
        "Test and refine: Last occurrence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: upper bound minus one",
        "Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty if target is absent."
    },
    {
        "C-229",
        "Searching",
        "Medium",
        "Implement: Search rotated array",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: find pivot then binary search",
        "4 5 6 7 0 1 2; 0",
        "4",
        "Then try: Assume distinct values."
    },
    {
        "C-230",
        "Searching",
        "Medium",
        "Test and refine: Search rotated array",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: find pivot then binary search",
        "Start with 4 5 6 7 0 1 2; 0; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Assume distinct values."
    },
    {
        "C-231",
        "Searching",
        "Medium",
        "Implement: Search rotated array",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: one-pass modified binary search",
        "4 5 6 7 0 1 2; 0",
        "4",
        "Then try: Assume distinct values."
    },
    {
        "C-232",
        "Searching",
        "Medium",
        "Test and refine: Search rotated array",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: one-pass modified binary search",
        "Start with 4 5 6 7 0 1 2; 0; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Assume distinct values."
    },
    {
        "C-233",
        "Searching",
        "Easy",
        "Implement: Integer square root",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: increment until next square exceeds n",
        "27",
        "5",
        "Then try: Do not overflow when squaring."
    },
    {
        "C-234",
        "Searching",
        "Easy",
        "Test and refine: Integer square root",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: increment until next square exceeds n",
        "Start with 27; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not overflow when squaring."
    },
    {
        "C-235",
        "Searching",
        "Easy",
        "Implement: Integer square root",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: binary search using division",
        "27",
        "5",
        "Then try: Do not overflow when squaring."
    },
    {
        "C-236",
        "Searching",
        "Easy",
        "Test and refine: Integer square root",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: binary search using division",
        "Start with 27; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not overflow when squaring."
    },
    {
        "C-237",
        "Searching",
        "Medium",
        "Implement: Peak element",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: scan neighbors",
        "1 2 3 1",
        "2",
        "Then try: Assume adjacent values differ."
    },
    {
        "C-238",
        "Searching",
        "Medium",
        "Test and refine: Peak element",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: scan neighbors",
        "Start with 1 2 3 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Assume adjacent values differ."
    },
    {
        "C-239",
        "Searching",
        "Medium",
        "Implement: Peak element",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: binary slope search",
        "1 2 3 1",
        "2",
        "Then try: Assume adjacent values differ."
    },
    {
        "C-240",
        "Searching",
        "Medium",
        "Test and refine: Peak element",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: binary slope search",
        "Start with 1 2 3 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Assume adjacent values differ."
    },
    {
        "C-241",
        "Recursion",
        "Easy",
        "Implement: Power",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: linear recursive multiplication",
        "2 10",
        "1024",
        "Then try: Compare O(n) and O(log n) methods."
    },
    {
        "C-242",
        "Recursion",
        "Easy",
        "Test and refine: Power",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: linear recursive multiplication",
        "Start with 2 10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Compare O(n) and O(log n) methods."
    },
    {
        "C-243",
        "Recursion",
        "Easy",
        "Implement: Power",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: exponentiation by squaring",
        "2 10",
        "1024",
        "Then try: Compare O(n) and O(log n) methods."
    },
    {
        "C-244",
        "Recursion",
        "Easy",
        "Test and refine: Power",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: exponentiation by squaring",
        "Start with 2 10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Compare O(n) and O(log n) methods."
    },
    {
        "C-245",
        "Recursion",
        "Medium",
        "Implement: Generate subsets",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: include/exclude recursion",
        "1 2",
        "[],[1],[2],[1,2]",
        "Then try: Include the empty subset."
    },
    {
        "C-246",
        "Recursion",
        "Medium",
        "Test and refine: Generate subsets",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: include/exclude recursion",
        "Start with 1 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Include the empty subset."
    },
    {
        "C-247",
        "Recursion",
        "Medium",
        "Implement: Generate subsets",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: iterative doubling",
        "1 2",
        "[],[1],[2],[1,2]",
        "Then try: Include the empty subset."
    },
    {
        "C-248",
        "Recursion",
        "Medium",
        "Test and refine: Generate subsets",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: iterative doubling",
        "Start with 1 2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Include the empty subset."
    },
    {
        "C-249",
        "Recursion",
        "Medium",
        "Implement: Unique permutations",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort and next_permutation",
        "aab",
        "aab,aba,baa",
        "Then try: Avoid duplicate outputs."
    },
    {
        "C-250",
        "Recursion",
        "Medium",
        "Test and refine: Unique permutations",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort and next_permutation",
        "Start with aab; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid duplicate outputs."
    },
    {
        "C-251",
        "Recursion",
        "Medium",
        "Implement: Unique permutations",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: backtracking with per-depth set",
        "aab",
        "aab,aba,baa",
        "Then try: Avoid duplicate outputs."
    },
    {
        "C-252",
        "Recursion",
        "Medium",
        "Test and refine: Unique permutations",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: backtracking with per-depth set",
        "Start with aab; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid duplicate outputs."
    },
    {
        "C-253",
        "Recursion",
        "Medium",
        "Implement: Combinations",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: enumerate bit masks",
        "n=4 k=2",
        "[1,2] ... [3,4]",
        "Then try: Prune branches with too few remaining values."
    },
    {
        "C-254",
        "Recursion",
        "Medium",
        "Test and refine: Combinations",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: enumerate bit masks",
        "Start with n=4 k=2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Prune branches with too few remaining values."
    },
    {
        "C-255",
        "Recursion",
        "Medium",
        "Implement: Combinations",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: backtracking by start index",
        "n=4 k=2",
        "[1,2] ... [3,4]",
        "Then try: Prune branches with too few remaining values."
    },
    {
        "C-256",
        "Recursion",
        "Medium",
        "Test and refine: Combinations",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: backtracking by start index",
        "Start with n=4 k=2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Prune branches with too few remaining values."
    },
    {
        "C-257",
        "Recursion",
        "Medium",
        "Implement: Balanced parentheses",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: generate then validate",
        "3",
        "((())),(()()),(())(),...",
        "Then try: Never allow a prefix with more closers than openers."
    },
    {
        "C-258",
        "Recursion",
        "Medium",
        "Test and refine: Balanced parentheses",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: generate then validate",
        "Start with 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Never allow a prefix with more closers than openers."
    },
    {
        "C-259",
        "Recursion",
        "Medium",
        "Implement: Balanced parentheses",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: constrained backtracking",
        "3",
        "((())),(()()),(())(),...",
        "Then try: Never allow a prefix with more closers than openers."
    },
    {
        "C-260",
        "Recursion",
        "Medium",
        "Test and refine: Balanced parentheses",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: constrained backtracking",
        "Start with 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Never allow a prefix with more closers than openers."
    },
    {
        "C-261",
        "Recursion",
        "Medium",
        "Implement: Maze paths",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: enumerate paths with visited set",
        "2x2 open grid",
        "DR,RD",
        "Then try: Prevent revisiting cells."
    },
    {
        "C-262",
        "Recursion",
        "Medium",
        "Test and refine: Maze paths",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: enumerate paths with visited set",
        "Start with 2x2 open grid; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Prevent revisiting cells."
    },
    {
        "C-263",
        "Recursion",
        "Medium",
        "Implement: Maze paths",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: backtracking with restore",
        "2x2 open grid",
        "DR,RD",
        "Then try: Prevent revisiting cells."
    },
    {
        "C-264",
        "Recursion",
        "Medium",
        "Test and refine: Maze paths",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: backtracking with restore",
        "Start with 2x2 open grid; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Prevent revisiting cells."
    },
    {
        "C-265",
        "Recursion",
        "Hard",
        "Implement: N queens",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: check board cells",
        "4",
        "2 solutions",
        "Then try: No two queens share row, column, or diagonal."
    },
    {
        "C-266",
        "Recursion",
        "Hard",
        "Test and refine: N queens",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: check board cells",
        "Start with 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: No two queens share row, column, or diagonal."
    },
    {
        "C-267",
        "Recursion",
        "Hard",
        "Implement: N queens",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: column and diagonal occupancy sets",
        "4",
        "2 solutions",
        "Then try: No two queens share row, column, or diagonal."
    },
    {
        "C-268",
        "Recursion",
        "Hard",
        "Test and refine: N queens",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: column and diagonal occupancy sets",
        "Start with 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: No two queens share row, column, or diagonal."
    },
    {
        "C-269",
        "Recursion",
        "Easy",
        "Implement: Tower of Hanoi",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive decomposition",
        "3",
        "7 moves",
        "Then try: Move only one disk and never put a larger disk on a smaller one."
    },
    {
        "C-270",
        "Recursion",
        "Easy",
        "Test and refine: Tower of Hanoi",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive decomposition",
        "Start with 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Move only one disk and never put a larger disk on a smaller one."
    },
    {
        "C-271",
        "Recursion",
        "Easy",
        "Implement: Tower of Hanoi",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: explicit move-stack simulation",
        "3",
        "7 moves",
        "Then try: Move only one disk and never put a larger disk on a smaller one."
    },
    {
        "C-272",
        "Recursion",
        "Easy",
        "Test and refine: Tower of Hanoi",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: explicit move-stack simulation",
        "Start with 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Move only one disk and never put a larger disk on a smaller one."
    },
    {
        "C-273",
        "StackQueue",
        "Easy",
        "Implement: Balanced brackets",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stack expected closing tokens",
        "([]{})",
        "true",
        "Then try: Test premature closing and mixed types."
    },
    {
        "C-274",
        "StackQueue",
        "Easy",
        "Test and refine: Balanced brackets",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stack expected closing tokens",
        "Start with ([]{}); add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Test premature closing and mixed types."
    },
    {
        "C-275",
        "StackQueue",
        "Easy",
        "Implement: Balanced brackets",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stack opening tokens with matching lookup",
        "([]{})",
        "true",
        "Then try: Test premature closing and mixed types."
    },
    {
        "C-276",
        "StackQueue",
        "Easy",
        "Test and refine: Balanced brackets",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stack opening tokens with matching lookup",
        "Start with ([]{}); add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Test premature closing and mixed types."
    },
    {
        "C-277",
        "StackQueue",
        "Medium",
        "Implement: Queue using stacks",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: transfer on every pop",
        "push 1 2; pop",
        "1",
        "Then try: Each element should move only amortized once."
    },
    {
        "C-278",
        "StackQueue",
        "Medium",
        "Test and refine: Queue using stacks",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: transfer on every pop",
        "Start with push 1 2; pop; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Each element should move only amortized once."
    },
    {
        "C-279",
        "StackQueue",
        "Medium",
        "Implement: Queue using stacks",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: lazy transfer when output stack empties",
        "push 1 2; pop",
        "1",
        "Then try: Each element should move only amortized once."
    },
    {
        "C-280",
        "StackQueue",
        "Medium",
        "Test and refine: Queue using stacks",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: lazy transfer when output stack empties",
        "Start with push 1 2; pop; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Each element should move only amortized once."
    },
    {
        "C-281",
        "StackQueue",
        "Medium",
        "Implement: Min stack",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: store pair(value,min-so-far)",
        "push 5 2 8; min",
        "2",
        "Then try: All operations should be O(1)."
    },
    {
        "C-282",
        "StackQueue",
        "Medium",
        "Test and refine: Min stack",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: store pair(value,min-so-far)",
        "Start with push 5 2 8; min; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: All operations should be O(1)."
    },
    {
        "C-283",
        "StackQueue",
        "Medium",
        "Implement: Min stack",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: store only minimum changes",
        "push 5 2 8; min",
        "2",
        "Then try: All operations should be O(1)."
    },
    {
        "C-284",
        "StackQueue",
        "Medium",
        "Test and refine: Min stack",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: store only minimum changes",
        "Start with push 5 2 8; min; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: All operations should be O(1)."
    },
    {
        "C-285",
        "StackQueue",
        "Medium",
        "Implement: Next greater element",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: scan right for each position",
        "4 5 2 25",
        "5 25 25 -1",
        "Then try: Use -1 when no greater element exists."
    },
    {
        "C-286",
        "StackQueue",
        "Medium",
        "Test and refine: Next greater element",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: scan right for each position",
        "Start with 4 5 2 25; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use -1 when no greater element exists."
    },
    {
        "C-287",
        "StackQueue",
        "Medium",
        "Implement: Next greater element",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: monotonic stack",
        "4 5 2 25",
        "5 25 25 -1",
        "Then try: Use -1 when no greater element exists."
    },
    {
        "C-288",
        "StackQueue",
        "Medium",
        "Test and refine: Next greater element",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: monotonic stack",
        "Start with 4 5 2 25; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use -1 when no greater element exists."
    },
    {
        "C-289",
        "StackQueue",
        "Hard",
        "Implement: Sliding maximum",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: multiset window",
        "1 3 -1 -3 5 3 6 7; k=3",
        "3 3 5 5 6 7",
        "Then try: Reject k=0 and handle k>n."
    },
    {
        "C-290",
        "StackQueue",
        "Hard",
        "Test and refine: Sliding maximum",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: multiset window",
        "Start with 1 3 -1 -3 5 3 6 7; k=3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject k=0 and handle k>n."
    },
    {
        "C-291",
        "StackQueue",
        "Hard",
        "Implement: Sliding maximum",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: monotonic deque",
        "1 3 -1 -3 5 3 6 7; k=3",
        "3 3 5 5 6 7",
        "Then try: Reject k=0 and handle k>n."
    },
    {
        "C-292",
        "StackQueue",
        "Hard",
        "Test and refine: Sliding maximum",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: monotonic deque",
        "Start with 1 3 -1 -3 5 3 6 7; k=3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject k=0 and handle k>n."
    },
    {
        "C-293",
        "StackQueue",
        "Medium",
        "Implement: Postfix evaluation",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: tokenize with operand stack",
        "2 3 4 * +",
        "14",
        "Then try: Reject missing operands and division by zero."
    },
    {
        "C-294",
        "StackQueue",
        "Medium",
        "Test and refine: Postfix evaluation",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: tokenize with operand stack",
        "Start with 2 3 4 * +; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject missing operands and division by zero."
    },
    {
        "C-295",
        "StackQueue",
        "Medium",
        "Implement: Postfix evaluation",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: parse tokens and apply operator table",
        "2 3 4 * +",
        "14",
        "Then try: Reject missing operands and division by zero."
    },
    {
        "C-296",
        "StackQueue",
        "Medium",
        "Test and refine: Postfix evaluation",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: parse tokens and apply operator table",
        "Start with 2 3 4 * +; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject missing operands and division by zero."
    },
    {
        "C-297",
        "ListsTrees",
        "Easy",
        "Implement: Reverse linked list",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: iterative pointer reversal",
        "1->2->3",
        "3->2->1",
        "Then try: Preserve ownership and terminate final next pointer."
    },
    {
        "C-298",
        "ListsTrees",
        "Easy",
        "Test and refine: Reverse linked list",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: iterative pointer reversal",
        "Start with 1->2->3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve ownership and terminate final next pointer."
    },
    {
        "C-299",
        "ListsTrees",
        "Easy",
        "Implement: Reverse linked list",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive head-tail return",
        "1->2->3",
        "3->2->1",
        "Then try: Preserve ownership and terminate final next pointer."
    },
    {
        "C-300",
        "ListsTrees",
        "Easy",
        "Test and refine: Reverse linked list",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive head-tail return",
        "Start with 1->2->3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Preserve ownership and terminate final next pointer."
    },
    {
        "C-301",
        "ListsTrees",
        "Easy",
        "Implement: Detect list cycle",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: visited address set",
        "1->2->3->2",
        "true",
        "Then try: Do not mutate list nodes."
    },
    {
        "C-302",
        "ListsTrees",
        "Easy",
        "Test and refine: Detect list cycle",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: visited address set",
        "Start with 1->2->3->2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not mutate list nodes."
    },
    {
        "C-303",
        "ListsTrees",
        "Easy",
        "Implement: Detect list cycle",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Floyd slow-fast pointers",
        "1->2->3->2",
        "true",
        "Then try: Do not mutate list nodes."
    },
    {
        "C-304",
        "ListsTrees",
        "Easy",
        "Test and refine: Detect list cycle",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Floyd slow-fast pointers",
        "Start with 1->2->3->2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Do not mutate list nodes."
    },
    {
        "C-305",
        "ListsTrees",
        "Easy",
        "Implement: Middle list node",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: count then advance halfway",
        "1->2->3->4->5",
        "3",
        "Then try: Define which middle is returned for even length."
    },
    {
        "C-306",
        "ListsTrees",
        "Easy",
        "Test and refine: Middle list node",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: count then advance halfway",
        "Start with 1->2->3->4->5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define which middle is returned for even length."
    },
    {
        "C-307",
        "ListsTrees",
        "Easy",
        "Implement: Middle list node",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: slow-fast pointers",
        "1->2->3->4->5",
        "3",
        "Then try: Define which middle is returned for even length."
    },
    {
        "C-308",
        "ListsTrees",
        "Easy",
        "Test and refine: Middle list node",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: slow-fast pointers",
        "Start with 1->2->3->4->5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define which middle is returned for even length."
    },
    {
        "C-309",
        "ListsTrees",
        "Medium",
        "Implement: BST insertion and lookup",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive operations",
        "insert 8,3,10; find 3",
        "true",
        "Then try: Specify duplicate-key behavior."
    },
    {
        "C-310",
        "ListsTrees",
        "Medium",
        "Test and refine: BST insertion and lookup",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive operations",
        "Start with insert 8,3,10; find 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Specify duplicate-key behavior."
    },
    {
        "C-311",
        "ListsTrees",
        "Medium",
        "Implement: BST insertion and lookup",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: iterative operations",
        "insert 8,3,10; find 3",
        "true",
        "Then try: Specify duplicate-key behavior."
    },
    {
        "C-312",
        "ListsTrees",
        "Medium",
        "Test and refine: BST insertion and lookup",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: iterative operations",
        "Start with insert 8,3,10; find 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Specify duplicate-key behavior."
    },
    {
        "C-313",
        "ListsTrees",
        "Medium",
        "Implement: Validate BST",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: inorder monotonicity",
        "root 5; left 1; right 7",
        "true",
        "Then try: Check full ancestor bounds, not only parent values."
    },
    {
        "C-314",
        "ListsTrees",
        "Medium",
        "Test and refine: Validate BST",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: inorder monotonicity",
        "Start with root 5; left 1; right 7; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Check full ancestor bounds, not only parent values."
    },
    {
        "C-315",
        "ListsTrees",
        "Medium",
        "Implement: Validate BST",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: propagate lower and upper bounds",
        "root 5; left 1; right 7",
        "true",
        "Then try: Check full ancestor bounds, not only parent values."
    },
    {
        "C-316",
        "ListsTrees",
        "Medium",
        "Test and refine: Validate BST",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: propagate lower and upper bounds",
        "Start with root 5; left 1; right 7; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Check full ancestor bounds, not only parent values."
    },
    {
        "C-317",
        "ListsTrees",
        "Easy",
        "Implement: Tree level order",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: queue by level width",
        "1 / 2 3 / 4 5",
        "[[1],[2,3],[4,5]]",
        "Then try: Return empty for a null root."
    },
    {
        "C-318",
        "ListsTrees",
        "Easy",
        "Test and refine: Tree level order",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: queue by level width",
        "Start with 1 / 2 3 / 4 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty for a null root."
    },
    {
        "C-319",
        "ListsTrees",
        "Easy",
        "Implement: Tree level order",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: queue with depth labels",
        "1 / 2 3 / 4 5",
        "[[1],[2,3],[4,5]]",
        "Then try: Return empty for a null root."
    },
    {
        "C-320",
        "ListsTrees",
        "Easy",
        "Test and refine: Tree level order",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: queue with depth labels",
        "Start with 1 / 2 3 / 4 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty for a null root."
    },
    {
        "C-321",
        "ListsTrees",
        "Medium",
        "Implement: Lowest common ancestor",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: search paths for each target",
        "BST nodes 2 and 8 under 5",
        "5",
        "Then try: Handle missing nodes explicitly."
    },
    {
        "C-322",
        "ListsTrees",
        "Medium",
        "Test and refine: Lowest common ancestor",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: search paths for each target",
        "Start with BST nodes 2 and 8 under 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle missing nodes explicitly."
    },
    {
        "C-323",
        "ListsTrees",
        "Medium",
        "Implement: Lowest common ancestor",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: single BST descent",
        "BST nodes 2 and 8 under 5",
        "5",
        "Then try: Handle missing nodes explicitly."
    },
    {
        "C-324",
        "ListsTrees",
        "Medium",
        "Test and refine: Lowest common ancestor",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: single BST descent",
        "Start with BST nodes 2 and 8 under 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle missing nodes explicitly."
    },
    {
        "C-325",
        "ListsTrees",
        "Medium",
        "Implement: Tree diameter",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: height helper at every node",
        "balanced 5-node tree",
        "3 edges",
        "Then try: Return edge count."
    },
    {
        "C-326",
        "ListsTrees",
        "Medium",
        "Test and refine: Tree diameter",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: height helper at every node",
        "Start with balanced 5-node tree; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return edge count."
    },
    {
        "C-327",
        "ListsTrees",
        "Medium",
        "Implement: Tree diameter",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: one postorder traversal",
        "balanced 5-node tree",
        "3 edges",
        "Then try: Return edge count."
    },
    {
        "C-328",
        "ListsTrees",
        "Medium",
        "Test and refine: Tree diameter",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: one postorder traversal",
        "Start with balanced 5-node tree; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return edge count."
    },
    {
        "C-329",
        "Graphs",
        "Easy",
        "Implement: Breadth-first traversal",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: queue and visited vector",
        "0:{1,2}; 1:{3}",
        "0 1 2 3",
        "Then try: Mark visited when enqueuing."
    },
    {
        "C-330",
        "Graphs",
        "Easy",
        "Test and refine: Breadth-first traversal",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: queue and visited vector",
        "Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Mark visited when enqueuing."
    },
    {
        "C-331",
        "Graphs",
        "Easy",
        "Implement: Breadth-first traversal",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: queue and distance array",
        "0:{1,2}; 1:{3}",
        "0 1 2 3",
        "Then try: Mark visited when enqueuing."
    },
    {
        "C-332",
        "Graphs",
        "Easy",
        "Test and refine: Breadth-first traversal",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: queue and distance array",
        "Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Mark visited when enqueuing."
    },
    {
        "C-333",
        "Graphs",
        "Easy",
        "Implement: Depth-first traversal",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive DFS",
        "0:{1,2}; 1:{3}",
        "0 1 3 2",
        "Then try: Avoid revisiting vertices in cycles."
    },
    {
        "C-334",
        "Graphs",
        "Easy",
        "Test and refine: Depth-first traversal",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive DFS",
        "Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid revisiting vertices in cycles."
    },
    {
        "C-335",
        "Graphs",
        "Easy",
        "Implement: Depth-first traversal",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: explicit stack",
        "0:{1,2}; 1:{3}",
        "0 1 3 2",
        "Then try: Avoid revisiting vertices in cycles."
    },
    {
        "C-336",
        "Graphs",
        "Easy",
        "Test and refine: Depth-first traversal",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: explicit stack",
        "Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Avoid revisiting vertices in cycles."
    },
    {
        "C-337",
        "Graphs",
        "Medium",
        "Implement: Cycle in undirected graph",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: DFS parent tracking",
        "triangle edges",
        "true",
        "Then try: Account for parent edge."
    },
    {
        "C-338",
        "Graphs",
        "Medium",
        "Test and refine: Cycle in undirected graph",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: DFS parent tracking",
        "Start with triangle edges; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Account for parent edge."
    },
    {
        "C-339",
        "Graphs",
        "Medium",
        "Implement: Cycle in undirected graph",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: disjoint-set union",
        "triangle edges",
        "true",
        "Then try: Account for parent edge."
    },
    {
        "C-340",
        "Graphs",
        "Medium",
        "Test and refine: Cycle in undirected graph",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: disjoint-set union",
        "Start with triangle edges; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Account for parent edge."
    },
    {
        "C-341",
        "Graphs",
        "Medium",
        "Implement: Topological order",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: DFS color states",
        "0->2,1->2",
        "0 1 2",
        "Then try: Report a cycle rather than partial order."
    },
    {
        "C-342",
        "Graphs",
        "Medium",
        "Test and refine: Topological order",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: DFS color states",
        "Start with 0->2,1->2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Report a cycle rather than partial order."
    },
    {
        "C-343",
        "Graphs",
        "Medium",
        "Implement: Topological order",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Kahn indegree queue",
        "0->2,1->2",
        "0 1 2",
        "Then try: Report a cycle rather than partial order."
    },
    {
        "C-344",
        "Graphs",
        "Medium",
        "Test and refine: Topological order",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Kahn indegree queue",
        "Start with 0->2,1->2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Report a cycle rather than partial order."
    },
    {
        "C-345",
        "Graphs",
        "Medium",
        "Implement: Shortest unweighted path",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: BFS predecessor array",
        "0-1-3; 0-2-3",
        "0 1 3",
        "Then try: Return empty when unreachable."
    },
    {
        "C-346",
        "Graphs",
        "Medium",
        "Test and refine: Shortest unweighted path",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: BFS predecessor array",
        "Start with 0-1-3; 0-2-3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty when unreachable."
    },
    {
        "C-347",
        "Graphs",
        "Medium",
        "Implement: Shortest unweighted path",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: bidirectional BFS",
        "0-1-3; 0-2-3",
        "0 1 3",
        "Then try: Return empty when unreachable."
    },
    {
        "C-348",
        "Graphs",
        "Medium",
        "Test and refine: Shortest unweighted path",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: bidirectional BFS",
        "Start with 0-1-3; 0-2-3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return empty when unreachable."
    },
    {
        "C-349",
        "Graphs",
        "Medium",
        "Implement: Dijkstra shortest paths",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: O(V^2) scan",
        "0-1:4, 0-2:1, 2-1:2",
        "0 3 1",
        "Then try: Reject negative edge weights."
    },
    {
        "C-350",
        "Graphs",
        "Medium",
        "Test and refine: Dijkstra shortest paths",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: O(V^2) scan",
        "Start with 0-1:4, 0-2:1, 2-1:2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject negative edge weights."
    },
    {
        "C-351",
        "Graphs",
        "Medium",
        "Implement: Dijkstra shortest paths",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: priority queue with stale-entry check",
        "0-1:4, 0-2:1, 2-1:2",
        "0 3 1",
        "Then try: Reject negative edge weights."
    },
    {
        "C-352",
        "Graphs",
        "Medium",
        "Test and refine: Dijkstra shortest paths",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: priority queue with stale-entry check",
        "Start with 0-1:4, 0-2:1, 2-1:2; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject negative edge weights."
    },
    {
        "C-353",
        "Graphs",
        "Medium",
        "Implement: Minimum spanning tree",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Prim with adjacency matrix",
        "edges 0-1:1,1-2:2,0-2:5",
        "3",
        "Then try: Report disconnected graph."
    },
    {
        "C-354",
        "Graphs",
        "Medium",
        "Test and refine: Minimum spanning tree",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Prim with adjacency matrix",
        "Start with edges 0-1:1,1-2:2,0-2:5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Report disconnected graph."
    },
    {
        "C-355",
        "Graphs",
        "Medium",
        "Implement: Minimum spanning tree",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Kruskal with disjoint set",
        "edges 0-1:1,1-2:2,0-2:5",
        "3",
        "Then try: Report disconnected graph."
    },
    {
        "C-356",
        "Graphs",
        "Medium",
        "Test and refine: Minimum spanning tree",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Kruskal with disjoint set",
        "Start with edges 0-1:1,1-2:2,0-2:5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Report disconnected graph."
    },
    {
        "C-357",
        "DynamicProgramming",
        "Easy",
        "Implement: Climb stairs",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: memoized recursion",
        "5",
        "8",
        "Then try: Take one or two steps."
    },
    {
        "C-358",
        "DynamicProgramming",
        "Easy",
        "Test and refine: Climb stairs",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: memoized recursion",
        "Start with 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Take one or two steps."
    },
    {
        "C-359",
        "DynamicProgramming",
        "Easy",
        "Implement: Climb stairs",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: rolling tabulation",
        "5",
        "8",
        "Then try: Take one or two steps."
    },
    {
        "C-360",
        "DynamicProgramming",
        "Easy",
        "Test and refine: Climb stairs",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: rolling tabulation",
        "Start with 5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Take one or two steps."
    },
    {
        "C-361",
        "DynamicProgramming",
        "Medium",
        "Implement: Minimum coins",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: top-down memoization",
        "1 3 4; amount=6",
        "2",
        "Then try: Return -1 when impossible."
    },
    {
        "C-362",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Minimum coins",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: top-down memoization",
        "Start with 1 3 4; amount=6; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return -1 when impossible."
    },
    {
        "C-363",
        "DynamicProgramming",
        "Medium",
        "Implement: Minimum coins",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: bottom-up tabulation",
        "1 3 4; amount=6",
        "2",
        "Then try: Return -1 when impossible."
    },
    {
        "C-364",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Minimum coins",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: bottom-up tabulation",
        "Start with 1 3 4; amount=6; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Return -1 when impossible."
    },
    {
        "C-365",
        "DynamicProgramming",
        "Medium",
        "Implement: Coin combinations",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive choose-or-skip",
        "1 2 5; amount=5",
        "4",
        "Then try: Order of coins must not create duplicate combinations."
    },
    {
        "C-366",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Coin combinations",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive choose-or-skip",
        "Start with 1 2 5; amount=5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Order of coins must not create duplicate combinations."
    },
    {
        "C-367",
        "DynamicProgramming",
        "Medium",
        "Implement: Coin combinations",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: one-dimensional table by coin",
        "1 2 5; amount=5",
        "4",
        "Then try: Order of coins must not create duplicate combinations."
    },
    {
        "C-368",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Coin combinations",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: one-dimensional table by coin",
        "Start with 1 2 5; amount=5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Order of coins must not create duplicate combinations."
    },
    {
        "C-369",
        "DynamicProgramming",
        "Medium",
        "Implement: Longest common subsequence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive memo table",
        "abcde ace",
        "3",
        "Then try: Subsequence need not be contiguous."
    },
    {
        "C-370",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Longest common subsequence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive memo table",
        "Start with abcde ace; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Subsequence need not be contiguous."
    },
    {
        "C-371",
        "DynamicProgramming",
        "Medium",
        "Implement: Longest common subsequence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: rolling-row tabulation",
        "abcde ace",
        "3",
        "Then try: Subsequence need not be contiguous."
    },
    {
        "C-372",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Longest common subsequence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: rolling-row tabulation",
        "Start with abcde ace; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Subsequence need not be contiguous."
    },
    {
        "C-373",
        "DynamicProgramming",
        "Medium",
        "Implement: Edit distance",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: memoized recursion",
        "horse ros",
        "3",
        "Then try: Insertion, deletion, and replacement each cost one."
    },
    {
        "C-374",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Edit distance",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: memoized recursion",
        "Start with horse ros; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Insertion, deletion, and replacement each cost one."
    },
    {
        "C-375",
        "DynamicProgramming",
        "Medium",
        "Implement: Edit distance",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: tabulation with two rows",
        "horse ros",
        "3",
        "Then try: Insertion, deletion, and replacement each cost one."
    },
    {
        "C-376",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Edit distance",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: tabulation with two rows",
        "Start with horse ros; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Insertion, deletion, and replacement each cost one."
    },
    {
        "C-377",
        "DynamicProgramming",
        "Medium",
        "Implement: Longest increasing subsequence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: O(n^2) DP",
        "10 9 2 5 3 7 101 18",
        "4",
        "Then try: Subsequence is not required to be contiguous."
    },
    {
        "C-378",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Longest increasing subsequence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: O(n^2) DP",
        "Start with 10 9 2 5 3 7 101 18; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Subsequence is not required to be contiguous."
    },
    {
        "C-379",
        "DynamicProgramming",
        "Medium",
        "Implement: Longest increasing subsequence",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: tails with lower_bound",
        "10 9 2 5 3 7 101 18",
        "4",
        "Then try: Subsequence is not required to be contiguous."
    },
    {
        "C-380",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Longest increasing subsequence",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: tails with lower_bound",
        "Start with 10 9 2 5 3 7 101 18; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Subsequence is not required to be contiguous."
    },
    {
        "C-381",
        "DynamicProgramming",
        "Medium",
        "Implement: 0/1 knapsack",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: 2D item-capacity table",
        "weights 1,3,4; values 15,20,30; cap 4",
        "35",
        "Then try: Each item can be selected at most once."
    },
    {
        "C-382",
        "DynamicProgramming",
        "Medium",
        "Test and refine: 0/1 knapsack",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: 2D item-capacity table",
        "Start with weights 1,3,4; values 15,20,30; cap 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Each item can be selected at most once."
    },
    {
        "C-383",
        "DynamicProgramming",
        "Medium",
        "Implement: 0/1 knapsack",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: 1D descending-capacity state",
        "weights 1,3,4; values 15,20,30; cap 4",
        "35",
        "Then try: Each item can be selected at most once."
    },
    {
        "C-384",
        "DynamicProgramming",
        "Medium",
        "Test and refine: 0/1 knapsack",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: 1D descending-capacity state",
        "Start with weights 1,3,4; values 15,20,30; cap 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Each item can be selected at most once."
    },
    {
        "C-385",
        "DynamicProgramming",
        "Medium",
        "Implement: Grid minimum path",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: recursive memoization",
        "1 3 1 / 1 5 1 / 4 2 1",
        "7",
        "Then try: Moves only right or down."
    },
    {
        "C-386",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Grid minimum path",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: recursive memoization",
        "Start with 1 3 1 / 1 5 1 / 4 2 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Moves only right or down."
    },
    {
        "C-387",
        "DynamicProgramming",
        "Medium",
        "Implement: Grid minimum path",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: single-row tabulation",
        "1 3 1 / 1 5 1 / 4 2 1",
        "7",
        "Then try: Moves only right or down."
    },
    {
        "C-388",
        "DynamicProgramming",
        "Medium",
        "Test and refine: Grid minimum path",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: single-row tabulation",
        "Start with 1 3 1 / 1 5 1 / 4 2 1; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Moves only right or down."
    },
    {
        "C-389",
        "OOP",
        "Medium",
        "Implement: Library loans",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Book and Member classes",
        "add book; borrow; return",
        "state updates correctly",
        "Then try: Reject borrowing unavailable books and returning unborrowed books."
    },
    {
        "C-390",
        "OOP",
        "Medium",
        "Test and refine: Library loans",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Book and Member classes",
        "Start with add book; borrow; return; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject borrowing unavailable books and returning unborrowed books."
    },
    {
        "C-391",
        "OOP",
        "Medium",
        "Implement: Library loans",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: Library owns records and validates operations",
        "add book; borrow; return",
        "state updates correctly",
        "Then try: Reject borrowing unavailable books and returning unborrowed books."
    },
    {
        "C-392",
        "OOP",
        "Medium",
        "Test and refine: Library loans",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: Library owns records and validates operations",
        "Start with add book; borrow; return; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject borrowing unavailable books and returning unborrowed books."
    },
    {
        "C-393",
        "OOP",
        "Medium",
        "Implement: Shape polymorphism",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: virtual interface",
        "circle radius 2; rectangle 2x3",
        "area and perimeter",
        "Then try: Store derived shapes through owning base pointers."
    },
    {
        "C-394",
        "OOP",
        "Medium",
        "Test and refine: Shape polymorphism",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: virtual interface",
        "Start with circle radius 2; rectangle 2x3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Store derived shapes through owning base pointers."
    },
    {
        "C-395",
        "OOP",
        "Medium",
        "Implement: Shape polymorphism",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: std::variant of shape types",
        "circle radius 2; rectangle 2x3",
        "area and perimeter",
        "Then try: Store derived shapes through owning base pointers."
    },
    {
        "C-396",
        "OOP",
        "Medium",
        "Test and refine: Shape polymorphism",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: std::variant of shape types",
        "Start with circle radius 2; rectangle 2x3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Store derived shapes through owning base pointers."
    },
    {
        "C-397",
        "OOP",
        "Medium",
        "Implement: Bank account transfer",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: withdraw then deposit with rollback",
        "balance 100 and 25; transfer 30",
        "70 and 55",
        "Then try: Transfer must not lose money on failure."
    },
    {
        "C-398",
        "OOP",
        "Medium",
        "Test and refine: Bank account transfer",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: withdraw then deposit with rollback",
        "Start with balance 100 and 25; transfer 30; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Transfer must not lose money on failure."
    },
    {
        "C-399",
        "OOP",
        "Medium",
        "Implement: Bank account transfer",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: validate both then commit",
        "balance 100 and 25; transfer 30",
        "70 and 55",
        "Then try: Transfer must not lose money on failure."
    },
    {
        "C-400",
        "OOP",
        "Medium",
        "Test and refine: Bank account transfer",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: validate both then commit",
        "Start with balance 100 and 25; transfer 30; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Transfer must not lose money on failure."
    },
    {
        "C-401",
        "OOP",
        "Easy",
        "Implement: Student gradebook",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: vector of Student records",
        "add marks 80,90; average",
        "85",
        "Then try: Validate mark bounds and empty class behavior."
    },
    {
        "C-402",
        "OOP",
        "Easy",
        "Test and refine: Student gradebook",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: vector of Student records",
        "Start with add marks 80,90; average; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate mark bounds and empty class behavior."
    },
    {
        "C-403",
        "OOP",
        "Easy",
        "Implement: Student gradebook",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: map student id to record",
        "add marks 80,90; average",
        "85",
        "Then try: Validate mark bounds and empty class behavior."
    },
    {
        "C-404",
        "OOP",
        "Easy",
        "Test and refine: Student gradebook",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: map student id to record",
        "Start with add marks 80,90; average; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate mark bounds and empty class behavior."
    },
    {
        "C-405",
        "OOP",
        "Medium",
        "Implement: Shopping cart",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: vector of cart lines",
        "add item x2 at 499 cents",
        "998 cents",
        "Then try: Use integer cents and validate quantity."
    },
    {
        "C-406",
        "OOP",
        "Medium",
        "Test and refine: Shopping cart",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: vector of cart lines",
        "Start with add item x2 at 499 cents; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use integer cents and validate quantity."
    },
    {
        "C-407",
        "OOP",
        "Medium",
        "Implement: Shopping cart",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: map SKU to aggregated quantity",
        "add item x2 at 499 cents",
        "998 cents",
        "Then try: Use integer cents and validate quantity."
    },
    {
        "C-408",
        "OOP",
        "Medium",
        "Test and refine: Shopping cart",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: map SKU to aggregated quantity",
        "Start with add item x2 at 499 cents; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Use integer cents and validate quantity."
    },
    {
        "C-409",
        "ModernCpp",
        "Easy",
        "Implement: Generic clamp",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: if-else comparisons",
        "value 12; bounds 0,10",
        "10",
        "Then try: Require a valid ordered range."
    },
    {
        "C-410",
        "ModernCpp",
        "Easy",
        "Test and refine: Generic clamp",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: if-else comparisons",
        "Start with value 12; bounds 0,10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Require a valid ordered range."
    },
    {
        "C-411",
        "ModernCpp",
        "Easy",
        "Implement: Generic clamp",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: std::min/std::max composition",
        "value 12; bounds 0,10",
        "10",
        "Then try: Require a valid ordered range."
    },
    {
        "C-412",
        "ModernCpp",
        "Easy",
        "Test and refine: Generic clamp",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: std::min/std::max composition",
        "Start with value 12; bounds 0,10; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Require a valid ordered range."
    },
    {
        "C-413",
        "ModernCpp",
        "Medium",
        "Implement: RAII file owner",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: unique_ptr with custom deleter",
        "open and read a file",
        "resource closes once",
        "Then try: Disable copying and support moving."
    },
    {
        "C-414",
        "ModernCpp",
        "Medium",
        "Test and refine: RAII file owner",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: unique_ptr with custom deleter",
        "Start with open and read a file; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Disable copying and support moving."
    },
    {
        "C-415",
        "ModernCpp",
        "Medium",
        "Implement: RAII file owner",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: small move-only wrapper",
        "open and read a file",
        "resource closes once",
        "Then try: Disable copying and support moving."
    },
    {
        "C-416",
        "ModernCpp",
        "Medium",
        "Test and refine: RAII file owner",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: small move-only wrapper",
        "Start with open and read a file; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Disable copying and support moving."
    },
    {
        "C-417",
        "ModernCpp",
        "Easy",
        "Implement: Optional parsing",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stringstream with end check",
        "42x",
        "empty",
        "Then try: Reject trailing characters and overflow."
    },
    {
        "C-418",
        "ModernCpp",
        "Easy",
        "Test and refine: Optional parsing",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stringstream with end check",
        "Start with 42x; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject trailing characters and overflow."
    },
    {
        "C-419",
        "ModernCpp",
        "Easy",
        "Implement: Optional parsing",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: from_chars",
        "42x",
        "empty",
        "Then try: Reject trailing characters and overflow."
    },
    {
        "C-420",
        "ModernCpp",
        "Easy",
        "Test and refine: Optional parsing",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: from_chars",
        "Start with 42x; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject trailing characters and overflow."
    },
    {
        "C-421",
        "ModernCpp",
        "Medium",
        "Implement: Variant message",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: std::visit with overloaded lambdas",
        "Text{\"hello\"}",
        "hello",
        "Then try: Handle every alternative at compile time."
    },
    {
        "C-422",
        "ModernCpp",
        "Medium",
        "Test and refine: Variant message",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: std::visit with overloaded lambdas",
        "Start with Text{\"hello\"}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle every alternative at compile time."
    },
    {
        "C-423",
        "ModernCpp",
        "Medium",
        "Implement: Variant message",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: std::get_if dispatch",
        "Text{\"hello\"}",
        "hello",
        "Then try: Handle every alternative at compile time."
    },
    {
        "C-424",
        "ModernCpp",
        "Medium",
        "Test and refine: Variant message",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: std::get_if dispatch",
        "Start with Text{\"hello\"}; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle every alternative at compile time."
    },
    {
        "C-425",
        "ModernCpp",
        "Easy",
        "Implement: Transform pipeline",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: copy_if then transform",
        "1 2 3 4",
        "4 9 16",
        "Then try: Keep even inputs and square them."
    },
    {
        "C-426",
        "ModernCpp",
        "Easy",
        "Test and refine: Transform pipeline",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: copy_if then transform",
        "Start with 1 2 3 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Keep even inputs and square them."
    },
    {
        "C-427",
        "ModernCpp",
        "Easy",
        "Implement: Transform pipeline",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: single loop with back_inserter",
        "1 2 3 4",
        "4 9 16",
        "Then try: Keep even inputs and square them."
    },
    {
        "C-428",
        "ModernCpp",
        "Easy",
        "Test and refine: Transform pipeline",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: single loop with back_inserter",
        "Start with 1 2 3 4; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Keep even inputs and square them."
    },
    {
        "C-429",
        "Applied",
        "Easy",
        "Implement: Invoice total",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: validate then sum",
        "2 items at 350 cents",
        "700",
        "Then try: Reject negative price and guard overflow."
    },
    {
        "C-430",
        "Applied",
        "Easy",
        "Test and refine: Invoice total",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: validate then sum",
        "Start with 2 items at 350 cents; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject negative price and guard overflow."
    },
    {
        "C-431",
        "Applied",
        "Easy",
        "Implement: Invoice total",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: checked multiply-accumulate",
        "2 items at 350 cents",
        "700",
        "Then try: Reject negative price and guard overflow."
    },
    {
        "C-432",
        "Applied",
        "Easy",
        "Test and refine: Invoice total",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: checked multiply-accumulate",
        "Start with 2 items at 350 cents; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject negative price and guard overflow."
    },
    {
        "C-433",
        "Applied",
        "Medium",
        "Implement: Inventory restock",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: find then update",
        "sku A, quantity 4, add 3",
        "quantity 7",
        "Then try: Reject unknown SKU and unsigned overflow."
    },
    {
        "C-434",
        "Applied",
        "Medium",
        "Test and refine: Inventory restock",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: find then update",
        "Start with sku A, quantity 4, add 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject unknown SKU and unsigned overflow."
    },
    {
        "C-435",
        "Applied",
        "Medium",
        "Implement: Inventory restock",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: map insert_or_assign policy",
        "sku A, quantity 4, add 3",
        "quantity 7",
        "Then try: Reject unknown SKU and unsigned overflow."
    },
    {
        "C-436",
        "Applied",
        "Medium",
        "Test and refine: Inventory restock",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: map insert_or_assign policy",
        "Start with sku A, quantity 4, add 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject unknown SKU and unsigned overflow."
    },
    {
        "C-437",
        "Applied",
        "Easy",
        "Implement: Meeting conflict",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: compare every pair",
        "9-10, 10-11",
        "true",
        "Then try: Back-to-back meetings are allowed."
    },
    {
        "C-438",
        "Applied",
        "Easy",
        "Test and refine: Meeting conflict",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: compare every pair",
        "Start with 9-10, 10-11; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Back-to-back meetings are allowed."
    },
    {
        "C-439",
        "Applied",
        "Easy",
        "Implement: Meeting conflict",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort by start then scan",
        "9-10, 10-11",
        "true",
        "Then try: Back-to-back meetings are allowed."
    },
    {
        "C-440",
        "Applied",
        "Easy",
        "Test and refine: Meeting conflict",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort by start then scan",
        "Start with 9-10, 10-11; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Back-to-back meetings are allowed."
    },
    {
        "C-441",
        "Applied",
        "Medium",
        "Implement: Select meetings",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: try subsets for small n",
        "1-3,2-4,3-5",
        "1-3 and 3-5",
        "Then try: Maximize count of non-overlapping intervals."
    },
    {
        "C-442",
        "Applied",
        "Medium",
        "Test and refine: Select meetings",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: try subsets for small n",
        "Start with 1-3,2-4,3-5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Maximize count of non-overlapping intervals."
    },
    {
        "C-443",
        "Applied",
        "Medium",
        "Implement: Select meetings",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: earliest finishing greedy",
        "1-3,2-4,3-5",
        "1-3 and 3-5",
        "Then try: Maximize count of non-overlapping intervals."
    },
    {
        "C-444",
        "Applied",
        "Medium",
        "Test and refine: Select meetings",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: earliest finishing greedy",
        "Start with 1-3,2-4,3-5; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Maximize count of non-overlapping intervals."
    },
    {
        "C-445",
        "Applied",
        "Medium",
        "Implement: CSV field escaping",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: scan and build result",
        "two, items",
        "\"two, items\"",
        "Then try: Double embedded quotes and quote fields containing comma, quote, or newline."
    },
    {
        "C-446",
        "Applied",
        "Medium",
        "Test and refine: CSV field escaping",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: scan and build result",
        "Start with two, items; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Double embedded quotes and quote fields containing comma, quote, or newline."
    },
    {
        "C-447",
        "Applied",
        "Medium",
        "Implement: CSV field escaping",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: detect quote need then append escaped characters",
        "two, items",
        "\"two, items\"",
        "Then try: Double embedded quotes and quote fields containing comma, quote, or newline."
    },
    {
        "C-448",
        "Applied",
        "Medium",
        "Test and refine: CSV field escaping",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: detect quote need then append escaped characters",
        "Start with two, items; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Double embedded quotes and quote fields containing comma, quote, or newline."
    },
    {
        "C-449",
        "Applied",
        "Easy",
        "Implement: Word frequency report",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: tokenize then count",
        "Hi hi!",
        "hi:2",
        "Then try: Ignore case and punctuation."
    },
    {
        "C-450",
        "Applied",
        "Easy",
        "Test and refine: Word frequency report",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: tokenize then count",
        "Start with Hi hi!; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Ignore case and punctuation."
    },
    {
        "C-451",
        "Applied",
        "Easy",
        "Implement: Word frequency report",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: single-pass character state",
        "Hi hi!",
        "hi:2",
        "Then try: Ignore case and punctuation."
    },
    {
        "C-452",
        "Applied",
        "Easy",
        "Test and refine: Word frequency report",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: single-pass character state",
        "Start with Hi hi!; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Ignore case and punctuation."
    },
    {
        "C-453",
        "Applied",
        "Hard",
        "Implement: Rate limiter",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: queue every request",
        "limit 3 per 10 seconds",
        "accept/reject",
        "Then try: Old timestamps expire at the window boundary."
    },
    {
        "C-454",
        "Applied",
        "Hard",
        "Test and refine: Rate limiter",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: queue every request",
        "Start with limit 3 per 10 seconds; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Old timestamps expire at the window boundary."
    },
    {
        "C-455",
        "Applied",
        "Hard",
        "Implement: Rate limiter",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: prune timestamp deque",
        "limit 3 per 10 seconds",
        "accept/reject",
        "Then try: Old timestamps expire at the window boundary."
    },
    {
        "C-456",
        "Applied",
        "Hard",
        "Test and refine: Rate limiter",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: prune timestamp deque",
        "Start with limit 3 per 10 seconds; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Old timestamps expire at the window boundary."
    },
    {
        "C-457",
        "Applied",
        "Easy",
        "Implement: Temperature summaries",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort then inspect",
        "18,20,22",
        "min 18 max 22 mean 20",
        "Then try: Reject empty data and non-finite readings."
    },
    {
        "C-458",
        "Applied",
        "Easy",
        "Test and refine: Temperature summaries",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort then inspect",
        "Start with 18,20,22; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject empty data and non-finite readings."
    },
    {
        "C-459",
        "Applied",
        "Easy",
        "Implement: Temperature summaries",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: one-pass min/max/sum",
        "18,20,22",
        "min 18 max 22 mean 20",
        "Then try: Reject empty data and non-finite readings."
    },
    {
        "C-460",
        "Applied",
        "Easy",
        "Test and refine: Temperature summaries",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: one-pass min/max/sum",
        "Start with 18,20,22; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject empty data and non-finite readings."
    },
    {
        "C-461",
        "Applied",
        "Medium",
        "Implement: Bank transaction ledger",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: replay into scalar",
        "deposit 100; withdraw 25",
        "75",
        "Then try: Reject overdraft and preserve transaction order."
    },
    {
        "C-462",
        "Applied",
        "Medium",
        "Test and refine: Bank transaction ledger",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: replay into scalar",
        "Start with deposit 100; withdraw 25; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject overdraft and preserve transaction order."
    },
    {
        "C-463",
        "Applied",
        "Medium",
        "Implement: Bank transaction ledger",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: validate into staged balance then commit",
        "deposit 100; withdraw 25",
        "75",
        "Then try: Reject overdraft and preserve transaction order."
    },
    {
        "C-464",
        "Applied",
        "Medium",
        "Test and refine: Bank transaction ledger",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: validate into staged balance then commit",
        "Start with deposit 100; withdraw 25; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject overdraft and preserve transaction order."
    },
    {
        "C-465",
        "Applied",
        "Medium",
        "Implement: URL query parser",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: split string into pairs",
        "/p?a=1&b=two",
        "a:1 b:two",
        "Then try: Handle missing values and percent escapes."
    },
    {
        "C-466",
        "Applied",
        "Medium",
        "Test and refine: URL query parser",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: split string into pairs",
        "Start with /p?a=1&b=two; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle missing values and percent escapes."
    },
    {
        "C-467",
        "Applied",
        "Medium",
        "Implement: URL query parser",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: single-pass delimiter state",
        "/p?a=1&b=two",
        "a:1 b:two",
        "Then try: Handle missing values and percent escapes."
    },
    {
        "C-468",
        "Applied",
        "Medium",
        "Test and refine: URL query parser",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: single-pass delimiter state",
        "Start with /p?a=1&b=two; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle missing values and percent escapes."
    },
    {
        "C-469",
        "Applied",
        "Medium",
        "Implement: Seat reservation",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: 2D boolean array",
        "reserve row 2 seat 3",
        "success",
        "Then try: Reject out-of-range and already reserved seats."
    },
    {
        "C-470",
        "Applied",
        "Medium",
        "Test and refine: Seat reservation",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: 2D boolean array",
        "Start with reserve row 2 seat 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject out-of-range and already reserved seats."
    },
    {
        "C-471",
        "Applied",
        "Medium",
        "Implement: Seat reservation",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: set of encoded seat keys",
        "reserve row 2 seat 3",
        "success",
        "Then try: Reject out-of-range and already reserved seats."
    },
    {
        "C-472",
        "Applied",
        "Medium",
        "Test and refine: Seat reservation",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: set of encoded seat keys",
        "Start with reserve row 2 seat 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject out-of-range and already reserved seats."
    },
    {
        "C-473",
        "Applied",
        "Easy",
        "Implement: Parking fee",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: simulate billing intervals",
        "08:30 to 10:00",
        "fee by policy",
        "Then try: Validate times and round partial billing units as specified."
    },
    {
        "C-474",
        "Applied",
        "Easy",
        "Test and refine: Parking fee",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: simulate billing intervals",
        "Start with 08:30 to 10:00; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate times and round partial billing units as specified."
    },
    {
        "C-475",
        "Applied",
        "Easy",
        "Implement: Parking fee",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: duration arithmetic and ceiling division",
        "08:30 to 10:00",
        "fee by policy",
        "Then try: Validate times and round partial billing units as specified."
    },
    {
        "C-476",
        "Applied",
        "Easy",
        "Test and refine: Parking fee",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: duration arithmetic and ceiling division",
        "Start with 08:30 to 10:00; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Validate times and round partial billing units as specified."
    },
    {
        "C-477",
        "Applied",
        "Medium",
        "Implement: Payroll summary",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: calculate employee-by-employee",
        "hourly rate 20, hours 42",
        "gross with overtime",
        "Then try: Apply overtime after 40 hours and guard invalid entries."
    },
    {
        "C-478",
        "Applied",
        "Medium",
        "Test and refine: Payroll summary",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: calculate employee-by-employee",
        "Start with hourly rate 20, hours 42; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Apply overtime after 40 hours and guard invalid entries."
    },
    {
        "C-479",
        "Applied",
        "Medium",
        "Implement: Payroll summary",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: separate pure pay calculation from report aggregation",
        "hourly rate 20, hours 42",
        "gross with overtime",
        "Then try: Apply overtime after 40 hours and guard invalid entries."
    },
    {
        "C-480",
        "Applied",
        "Medium",
        "Test and refine: Payroll summary",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: separate pure pay calculation from report aggregation",
        "Start with hourly rate 20, hours 42; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Apply overtime after 40 hours and guard invalid entries."
    },
    {
        "C-481",
        "Applied",
        "Medium",
        "Implement: Command parser",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: stringstream tokenization",
        "MOVE 4 7",
        "Move{4,7}",
        "Then try: Reject missing, extra, or malformed arguments."
    },
    {
        "C-482",
        "Applied",
        "Medium",
        "Test and refine: Command parser",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: stringstream tokenization",
        "Start with MOVE 4 7; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject missing, extra, or malformed arguments."
    },
    {
        "C-483",
        "Applied",
        "Medium",
        "Implement: Command parser",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: tokenize then validate with from_chars",
        "MOVE 4 7",
        "Move{4,7}",
        "Then try: Reject missing, extra, or malformed arguments."
    },
    {
        "C-484",
        "Applied",
        "Medium",
        "Test and refine: Command parser",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: tokenize then validate with from_chars",
        "Start with MOVE 4 7; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Reject missing, extra, or malformed arguments."
    },
    {
        "C-485",
        "Applied",
        "Medium",
        "Implement: Task priority queue",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: sort vector on pop",
        "add priorities 2,5; pop",
        "priority 5 first",
        "Then try: Define stable ordering for equal priorities."
    },
    {
        "C-486",
        "Applied",
        "Medium",
        "Test and refine: Task priority queue",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: sort vector on pop",
        "Start with add priorities 2,5; pop; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define stable ordering for equal priorities."
    },
    {
        "C-487",
        "Applied",
        "Medium",
        "Implement: Task priority queue",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: heap plus insertion sequence",
        "add priorities 2,5; pop",
        "priority 5 first",
        "Then try: Define stable ordering for equal priorities."
    },
    {
        "C-488",
        "Applied",
        "Medium",
        "Test and refine: Task priority queue",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: heap plus insertion sequence",
        "Start with add priorities 2,5; pop; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define stable ordering for equal priorities."
    },
    {
        "C-489",
        "Applied",
        "Medium",
        "Implement: Retry backoff",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: repeated doubling",
        "5, 100, 500",
        "100 200 400 500 500",
        "Then try: Cap exponential growth without overflow."
    },
    {
        "C-490",
        "Applied",
        "Medium",
        "Test and refine: Retry backoff",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: repeated doubling",
        "Start with 5, 100, 500; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Cap exponential growth without overflow."
    },
    {
        "C-491",
        "Applied",
        "Medium",
        "Implement: Retry backoff",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: checked shift or capped recurrence",
        "5, 100, 500",
        "100 200 400 500 500",
        "Then try: Cap exponential growth without overflow."
    },
    {
        "C-492",
        "Applied",
        "Medium",
        "Test and refine: Retry backoff",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: checked shift or capped recurrence",
        "Start with 5, 100, 500; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Cap exponential growth without overflow."
    },
    {
        "C-493",
        "Applied",
        "Easy",
        "Implement: File extension count",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: find last dot in each basename",
        "a.cpp b.cpp c.txt",
        "cpp:2 txt:1",
        "Then try: Handle hidden files and paths without extension by policy."
    },
    {
        "C-494",
        "Applied",
        "Easy",
        "Test and refine: File extension count",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: find last dot in each basename",
        "Start with a.cpp b.cpp c.txt; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle hidden files and paths without extension by policy."
    },
    {
        "C-495",
        "Applied",
        "Easy",
        "Implement: File extension count",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: filesystem path extension",
        "a.cpp b.cpp c.txt",
        "cpp:2 txt:1",
        "Then try: Handle hidden files and paths without extension by policy."
    },
    {
        "C-496",
        "Applied",
        "Easy",
        "Test and refine: File extension count",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: filesystem path extension",
        "Start with a.cpp b.cpp c.txt; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Handle hidden files and paths without extension by policy."
    },
    {
        "C-497",
        "Applied",
        "Easy",
        "Implement: Pagination",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: copy selected indices",
        "page 1 size 3",
        "rows 3..5",
        "Then try: Define zero-based pages and handle empty/out-of-range pages."
    },
    {
        "C-498",
        "Applied",
        "Easy",
        "Test and refine: Pagination",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: copy selected indices",
        "Start with page 1 size 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define zero-based pages and handle empty/out-of-range pages."
    },
    {
        "C-499",
        "Applied",
        "Easy",
        "Implement: Pagination",
        "Implement the stated behavior and document edge cases. Write a complete solution in the target language.",
        "Suggested approach: iterator range with clamped bounds",
        "page 1 size 3",
        "rows 3..5",
        "Then try: Define zero-based pages and handle empty/out-of-range pages."
    },
    {
        "C-500",
        "Applied",
        "Easy",
        "Test and refine: Pagination",
        "Create a small test table, then make the implementation handle boundary cases.",
        "Compare a direct solution with: iterator range with clamped bounds",
        "Start with page 1 size 3; add empty, singleton, and boundary inputs.",
        "Correct sample result plus documented behavior for each edge case.",
        "Further challenge: Define zero-based pages and handle empty/out-of-range pages."
    },
};

static void print_question(const PracticeQuestion *question) {
    printf("%s [%s, %s] %s\n", question->id, question->topic, question->level, question->title);
    printf("  Task: %s\n  Approach: %s\n", question->task, question->approach);
    printf("  Sample: %s\n  Expected: %s\n", question->sample, question->expected);
    printf("  Extension: %s\n", question->extension);
}

static void print_all_questions(void) {
    printf("Practice bank: %zu questions\n", ARRAY_LENGTH(PRACTICE_QUESTIONS));
    for (size_t i = 0; i < ARRAY_LENGTH(PRACTICE_QUESTIONS); ++i)
        print_question(&PRACTICE_QUESTIONS[i]);
}

static void print_questions_for_topic(const char *topic) {
    size_t found = 0;
    for (size_t i = 0; i < ARRAY_LENGTH(PRACTICE_QUESTIONS); ++i)
        if (strcmp(PRACTICE_QUESTIONS[i].topic, topic) == 0) {
            print_question(&PRACTICE_QUESTIONS[i]);
            ++found;
        }
    if (found == 0) printf("No questions for topic: %s\n", topic);
}

static int print_question_by_id(const char *id) {
    for (size_t i = 0; i < ARRAY_LENGTH(PRACTICE_QUESTIONS); ++i)
        if (strcmp(PRACTICE_QUESTIONS[i].id, id) == 0) {
            print_question(&PRACTICE_QUESTIONS[i]);
            return 0;
        }
    fprintf(stderr, "unknown question id: %s\n", id);
    return 2;
}

static void print_topics(void) {
    puts("demo topics: basics math arrays strings sorting structures");
    puts("additional implementations: recursion lists trees graphs dp oop files");
    puts("practice: --questions [topic] | --question C-P001");
}

int main(int argc, char **argv) {
    if (argc < 2 || strcmp(argv[1], "--list") == 0) { print_topics(); return 0; }
    if (strcmp(argv[1], "--questions") == 0) {
        if (argc >= 3) print_questions_for_topic(argv[2]);
        else print_all_questions();
        return 0;
    }
    if (strcmp(argv[1], "--question") == 0 && argc >= 3) return print_question_by_id(argv[2]);
    if (strcmp(argv[1], "basics") == 0) demo_basics();
    else if (strcmp(argv[1], "math") == 0) demo_math();
    else if (strcmp(argv[1], "arrays") == 0) demo_arrays();
    else if (strcmp(argv[1], "strings") == 0) demo_strings();
    else if (strcmp(argv[1], "sorting") == 0) demo_sorting();
    else if (strcmp(argv[1], "structures") == 0) demo_structures();
    else { fprintf(stderr, "unknown topic: %s\n", argv[1]); return 2; }
    return 0;
}
