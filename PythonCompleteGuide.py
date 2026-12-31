"""PythonCompleteGuide.py -- standalone topic-wise Python 3 learning guide.

Run `python PythonCompleteGuide.py --list`, a topic name, or `--questions`.
The examples use only the Python standard library.
"""

from __future__ import annotations

from collections import Counter, defaultdict, deque
from dataclasses import dataclass, field
from functools import lru_cache, reduce
from heapq import heappush, heappop, heapify
from itertools import combinations, permutations, product
from math import gcd, isqrt, sqrt
from pathlib import Path
from typing import Callable, Iterable, Iterator, Optional, Sequence, TypeVar

T = TypeVar("T")


# 01. Values, expressions, input validation, and control flow.
def sign_of(value: int) -> int:
    return (value > 0) - (value < 0)


def parity(value: int) -> str:
    return "even" if value % 2 == 0 else "odd"


def is_leap_year(year: int) -> bool:
    if year < 1:
        raise ValueError("year must be positive")
    return year % 400 == 0 or (year % 4 == 0 and year % 100 != 0)


def maximum_of_three(first: int, second: int, third: int) -> int:
    return max(first, second, third)


def grade_for(percentage: float) -> str:
    if not 0 <= percentage <= 100:
        raise ValueError("percentage must be in [0, 100]")
    for threshold, grade in ((90, "A"), (80, "B"), (70, "C"), (60, "D"), (40, "E")):
        if percentage >= threshold:
            return grade
    return "F"


def triangle_kind(a: float, b: float, c: float) -> str:
    if min(a, b, c) <= 0 or a + b <= c or a + c <= b or b + c <= a:
        return "invalid"
    if a == b == c:
        return "equilateral"
    if a == b or b == c or a == c:
        return "isosceles"
    return "scalene"


def celsius_to_fahrenheit(celsius: float) -> float:
    return celsius * 9 / 5 + 32


def safe_divide(numerator: float, denominator: float) -> Optional[float]:
    return None if denominator == 0 else numerator / denominator


def parse_integer(text: str) -> Optional[int]:
    try:
        return int(text.strip())
    except ValueError:
        return None


def multiplication_table(value: int, through: int = 10) -> list[str]:
    if through < 0:
        raise ValueError("limit cannot be negative")
    return [f"{value} x {i} = {value * i}" for i in range(1, through + 1)]


def arithmetic_sum(first: int, last: int) -> int:
    if last < first:
        return 0
    count = last - first + 1
    return count * (first + last) // 2


def rectangle_pattern(rows: int, columns: int, fill: str = "*") -> str:
    if rows < 0 or columns < 0 or len(fill) != 1:
        raise ValueError("invalid pattern dimensions or fill")
    return "\n".join(fill * columns for _ in range(rows))


def pyramid_pattern(height: int, fill: str = "*") -> str:
    if height < 0:
        raise ValueError("height cannot be negative")
    return "\n".join(" " * (height - row) + fill * (2 * row - 1)
                     for row in range(1, height + 1))


# 02. Number theory and digit algorithms.
def gcd_iterative(first: int, second: int) -> int:
    first, second = abs(first), abs(second)
    while second:
        first, second = second, first % second
    return first


def gcd_recursive(first: int, second: int) -> int:
    return abs(first) if second == 0 else gcd_recursive(second, first % second)


def lcm(first: int, second: int) -> int:
    if first == 0 or second == 0:
        return 0
    return abs(first // gcd_iterative(first, second) * second)


def is_prime(value: int) -> bool:
    if value < 2:
        return False
    if value % 2 == 0:
        return value == 2
    return all(value % divisor for divisor in range(3, isqrt(value) + 1, 2))


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    prime = bytearray(b"\x01") * (limit + 1)
    prime[0:2] = b"\x00\x00"
    for value in range(2, isqrt(limit) + 1):
        if prime[value]:
            prime[value * value : limit + 1 : value] = b"\x00" * ((limit - value * value) // value + 1)
    return [value for value, flag in enumerate(prime) if flag]


def prime_factors(value: int) -> list[int]:
    if value < 1:
        raise ValueError("factorization expects a positive integer")
    factors: list[int] = []
    divisor = 2
    while divisor <= value // divisor:
        while value % divisor == 0:
            factors.append(divisor)
            value //= divisor
        divisor += 1
    if value > 1:
        factors.append(value)
    return factors


def factorial(value: int) -> int:
    if value < 0:
        raise ValueError("factorial is undefined for negative integers")
    result = 1
    for factor in range(2, value + 1):
        result *= factor
    return result


def fibonacci_iterative(index: int) -> int:
    if index < 0:
        raise ValueError("index cannot be negative")
    previous, current = 0, 1
    for _ in range(index):
        previous, current = current, previous + current
    return previous


@lru_cache(maxsize=None)
def fibonacci_memoized(index: int) -> int:
    if index < 0:
        raise ValueError("index cannot be negative")
    if index < 2:
        return index
    return fibonacci_memoized(index - 1) + fibonacci_memoized(index - 2)


def digit_sum(value: int) -> int:
    return sum(int(character) for character in str(abs(value)))


def reverse_integer(value: int) -> int:
    sign = -1 if value < 0 else 1
    return sign * int(str(abs(value))[::-1])


def is_palindrome_number(value: int) -> bool:
    return value >= 0 and str(value) == str(value)[::-1]


def is_armstrong(value: int) -> bool:
    if value < 0:
        return False
    digits = [int(character) for character in str(value)]
    return sum(digit ** len(digits) for digit in digits) == value


def is_perfect(value: int) -> bool:
    if value < 2:
        return False
    total = 1
    for divisor in range(2, isqrt(value) + 1):
        if value % divisor == 0:
            total += divisor
            if divisor != value // divisor:
                total += value // divisor
    return total == value


def decimal_to_binary(value: int) -> str:
    if value < 0:
        raise ValueError("unsigned conversion expects nonnegative input")
    return format(value, "b")


def pascal_row(row: int) -> list[int]:
    if row < 0:
        raise ValueError("row must be nonnegative")
    result = [1]
    for column in range(row):
        result.append(result[-1] * (row - column) // (column + 1))
    return result


# 03. Lists, tuples, dictionaries, matrices, and sequence problems.
def second_largest_distinct(values: Sequence[int]) -> Optional[int]:
    unique = sorted(set(values))
    return unique[-2] if len(unique) >= 2 else None


def rotate_left(values: Sequence[T], amount: int) -> list[T]:
    if not values:
        return []
    amount %= len(values)
    return list(values[amount:]) + list(values[:amount])


def rotate_right(values: Sequence[T], amount: int) -> list[T]:
    return rotate_left(values, -amount)


def move_zeroes(values: Sequence[int]) -> list[int]:
    nonzero = [value for value in values if value != 0]
    return nonzero + [0] * (len(values) - len(nonzero))


def two_sum(values: Sequence[int], target: int) -> Optional[tuple[int, int]]:
    first_index: dict[int, int] = {}
    for index, value in enumerate(values):
        complement = target - value
        if complement in first_index:
            return first_index[complement], index
        first_index.setdefault(value, index)
    return None


def maximum_subarray_sum(values: Sequence[int]) -> int:
    if not values:
        raise ValueError("maximum subarray needs at least one value")
    ending = best = values[0]
    for value in values[1:]:
        ending = max(value, ending + value)
        best = max(best, ending)
    return best


def product_except_self(values: Sequence[int]) -> list[int]:
    result = [1] * len(values)
    prefix = 1
    for index, value in enumerate(values):
        result[index] = prefix
        prefix *= value
    suffix = 1
    for index in range(len(values) - 1, -1, -1):
        result[index] *= suffix
        suffix *= values[index]
    return result


def merge_sorted(left: Sequence[T], right: Sequence[T]) -> list[T]:
    result: list[T] = []
    i = j = 0
    while i < len(left) and j < len(right):
        if left[i] <= right[j]:
            result.append(left[i]); i += 1
        else:
            result.append(right[j]); j += 1
    return result + list(left[i:]) + list(right[j:])


def matrix_transpose(matrix: Sequence[Sequence[T]]) -> list[list[T]]:
    if not matrix:
        return []
    width = len(matrix[0])
    if any(len(row) != width for row in matrix):
        raise ValueError("matrix must be rectangular")
    return [[matrix[row][column] for row in range(len(matrix))] for column in range(width)]


def spiral_order(matrix: Sequence[Sequence[T]]) -> list[T]:
    if not matrix or not matrix[0]:
        return []
    rows, columns = len(matrix), len(matrix[0])
    if any(len(row) != columns for row in matrix):
        raise ValueError("matrix must be rectangular")
    result: list[T] = []
    top, bottom, left, right = 0, rows - 1, 0, columns - 1
    while top <= bottom and left <= right:
        result.extend(matrix[top][left : right + 1]); top += 1
        for row in range(top, bottom + 1): result.append(matrix[row][right])
        right -= 1
        if top <= bottom:
            result.extend(reversed(matrix[bottom][left : right + 1])); bottom -= 1
        if left <= right:
            for row in range(bottom, top - 1, -1): result.append(matrix[row][left])
            left += 1
    return result


def prefix_sums(values: Sequence[int]) -> list[int]:
    result = [0]
    for value in values:
        result.append(result[-1] + value)
    return result


def frequencies(values: Iterable[T]) -> Counter[T]:
    return Counter(values)


def longest_increasing_run(values: Sequence[int]) -> int:
    if not values:
        return 0
    best = current = 1
    for previous, value in zip(values, values[1:]):
        current = current + 1 if value > previous else 1
        best = max(best, current)
    return best


# 04. Strings, parsing, and text processing.
def reverse_words(text: str) -> str:
    return " ".join(reversed(text.split()))


def relaxed_palindrome(text: str) -> bool:
    filtered = "".join(character.casefold() for character in text if character.isalnum())
    return filtered == filtered[::-1]


def are_anagrams(first: str, second: str) -> bool:
    return Counter(first) == Counter(second)


def first_unique_character(text: str) -> Optional[str]:
    counts = Counter(text)
    return next((character for character in text if counts[character] == 1), None)


def run_length_encode(text: str) -> str:
    if not text:
        return ""
    chunks: list[str] = []
    start = 0
    for index in range(1, len(text) + 1):
        if index == len(text) or text[index] != text[start]:
            chunks.append(f"{text[start]}{index - start}")
            start = index
    return "".join(chunks)


def longest_unique_substring(text: str) -> int:
    last_seen: dict[str, int] = {}
    start = best = 0
    for index, character in enumerate(text):
        if last_seen.get(character, -1) >= start:
            start = last_seen[character] + 1
        last_seen[character] = index
        best = max(best, index - start + 1)
    return best


def common_prefix(words: Sequence[str]) -> str:
    if not words:
        return ""
    prefix = words[0]
    for word in words[1:]:
        while not word.startswith(prefix):
            prefix = prefix[:-1]
            if not prefix:
                return ""
    return prefix


def find_all_naive(text: str, pattern: str) -> list[int]:
    if not pattern:
        raise ValueError("pattern cannot be empty")
    return [index for index in range(len(text) - len(pattern) + 1)
            if text[index : index + len(pattern)] == pattern]


def caesar_cipher(text: str, shift: int) -> str:
    shift %= 26
    result: list[str] = []
    for character in text:
        if "a" <= character <= "z":
            result.append(chr((ord(character) - ord("a") + shift) % 26 + ord("a")))
        elif "A" <= character <= "Z":
            result.append(chr((ord(character) - ord("A") + shift) % 26 + ord("A")))
        else:
            result.append(character)
    return "".join(result)


def word_report(text: str) -> dict[str, int]:
    normalized = "".join(character.casefold() if character.isalnum() else " " for character in text)
    return dict(Counter(normalized.split()))


# 05. Searching and sorting algorithms.
def binary_search(values: Sequence[T], target: T) -> Optional[int]:
    low, high = 0, len(values)
    while low < high:
        middle = low + (high - low) // 2
        if values[middle] < target:
            low = middle + 1
        elif target < values[middle]:
            high = middle
        else:
            return middle
    return None


def lower_bound(values: Sequence[T], target: T) -> int:
    low, high = 0, len(values)
    while low < high:
        middle = (low + high) // 2
        if values[middle] < target: low = middle + 1
        else: high = middle
    return low


def bubble_sort(values: Sequence[T]) -> list[T]:
    result = list(values)
    for end in range(len(result), 1, -1):
        changed = False
        for index in range(1, end):
            if result[index - 1] > result[index]:
                result[index - 1], result[index] = result[index], result[index - 1]
                changed = True
        if not changed: break
    return result


def insertion_sort(values: Sequence[T]) -> list[T]:
    result = list(values)
    for index in range(1, len(result)):
        item = result[index]
        hole = index
        while hole and result[hole - 1] > item:
            result[hole] = result[hole - 1]
            hole -= 1
        result[hole] = item
    return result


def merge_sort(values: Sequence[T]) -> list[T]:
    if len(values) < 2:
        return list(values)
    middle = len(values) // 2
    return merge_sorted(merge_sort(values[:middle]), merge_sort(values[middle:]))


def quick_sort(values: Sequence[T]) -> list[T]:
    if len(values) < 2:
        return list(values)
    pivot = values[len(values) // 2]
    smaller = [value for value in values if value < pivot]
    equal = [value for value in values if value == pivot]
    larger = [value for value in values if value > pivot]
    return quick_sort(smaller) + equal + quick_sort(larger)


def sort_colors(values: Sequence[int]) -> list[int]:
    if any(value not in (0, 1, 2) for value in values):
        raise ValueError("colors must be 0, 1, or 2")
    counts = Counter(values)
    return [color for color in (0, 1, 2) for _ in range(counts[color])]


def k_largest(values: Sequence[int], count: int) -> list[int]:
    if count < 0:
        raise ValueError("count cannot be negative")
    return sorted(values, reverse=True)[:count]


# 06. Recursion, combinations, and backtracking.
def recursive_sum(value: int) -> int:
    if value < 0:
        raise ValueError("value must be nonnegative")
    return 0 if value == 0 else value + recursive_sum(value - 1)


def fast_power(base: int, exponent: int) -> int:
    if exponent < 0:
        raise ValueError("integer power example expects nonnegative exponent")
    if exponent == 0:
        return 1
    half = fast_power(base, exponent // 2)
    return half * half if exponent % 2 == 0 else half * half * base


def subsets(values: Sequence[T]) -> list[list[T]]:
    result: list[list[T]] = [[]]
    for value in values:
        result += [subset + [value] for subset in result]
    return result


def unique_subsets(values: Sequence[T]) -> list[list[T]]:
    ordered = sorted(values)
    result: list[list[T]] = []
    def visit(start: int, current: list[T]) -> None:
        result.append(current.copy())
        for index in range(start, len(ordered)):
            if index > start and ordered[index] == ordered[index - 1]: continue
            current.append(ordered[index]); visit(index + 1, current); current.pop()
    visit(0, [])
    return result


def permutations_of(values: Sequence[T]) -> list[tuple[T, ...]]:
    return list(permutations(values))


def combinations_of(values: Sequence[T], size: int) -> list[tuple[T, ...]]:
    if size < 0:
        raise ValueError("size cannot be negative")
    return list(combinations(values, size))


def balanced_parentheses(pairs: int) -> list[str]:
    if pairs < 0:
        raise ValueError("pairs cannot be negative")
    result: list[str] = []
    def build(opened: int, closed: int, current: str) -> None:
        if len(current) == pairs * 2:
            result.append(current); return
        if opened < pairs: build(opened + 1, closed, current + "(")
        if closed < opened: build(opened, closed + 1, current + ")")
    build(0, 0, "")
    return result


def maze_paths(grid: Sequence[Sequence[int]]) -> list[str]:
    if not grid or not grid[0]: return []
    rows, columns = len(grid), len(grid[0])
    if any(len(row) != columns for row in grid): raise ValueError("grid must be rectangular")
    result: list[str] = []
    def visit(row: int, column: int, path: str, seen: set[tuple[int, int]]) -> None:
        if not (0 <= row < rows and 0 <= column < columns) or not grid[row][column]: return
        if (row, column) in seen: return
        if (row, column) == (rows - 1, columns - 1): result.append(path); return
        seen.add((row, column))
        for dr, dc, letter in ((1, 0, "D"), (0, 1, "R"), (-1, 0, "U"), (0, -1, "L")):
            visit(row + dr, column + dc, path + letter, seen)
        seen.remove((row, column))
    visit(0, 0, "", set())
    return result


# 07. Stack, queue, heap, and linked structures.
class MinStack:
    def __init__(self) -> None:
        self._items: list[tuple[int, int]] = []
    def push(self, value: int) -> None:
        minimum = min(value, self._items[-1][1]) if self._items else value
        self._items.append((value, minimum))
    def pop(self) -> Optional[int]:
        return self._items.pop()[0] if self._items else None
    def minimum(self) -> Optional[int]:
        return self._items[-1][1] if self._items else None


class QueueFromStacks:
    def __init__(self) -> None:
        self._incoming: list[T] = []
        self._outgoing: list[T] = []
    def push(self, value: T) -> None:
        self._incoming.append(value)
    def _transfer(self) -> None:
        if not self._outgoing:
            while self._incoming: self._outgoing.append(self._incoming.pop())
    def pop(self) -> Optional[T]:
        self._transfer()
        return self._outgoing.pop() if self._outgoing else None


def sliding_window_maximum(values: Sequence[int], width: int) -> list[int]:
    if width <= 0: raise ValueError("width must be positive")
    if width > len(values): return []
    candidates: deque[int] = deque()
    result: list[int] = []
    for index, value in enumerate(values):
        while candidates and candidates[0] <= index - width: candidates.popleft()
        while candidates and values[candidates[-1]] <= value: candidates.pop()
        candidates.append(index)
        if index + 1 >= width: result.append(values[candidates[0]])
    return result


def next_greater(values: Sequence[int]) -> list[int]:
    answer = [-1] * len(values)
    waiting: list[int] = []
    for index, value in enumerate(values):
        while waiting and values[waiting[-1]] < value: answer[waiting.pop()] = value
        waiting.append(index)
    return answer


@dataclass
class ListNode:
    value: int
    next: Optional["ListNode"] = None


def linked_list_from(values: Iterable[int]) -> Optional[ListNode]:
    head: Optional[ListNode] = None
    tail: Optional[ListNode] = None
    for value in values:
        node = ListNode(value)
        if tail is None: head = node
        else: tail.next = node
        tail = node
    return head


def reverse_linked_list(head: Optional[ListNode]) -> Optional[ListNode]:
    previous: Optional[ListNode] = None
    current = head
    while current is not None:
        following = current.next
        current.next = previous
        previous, current = current, following
    return previous


# 08. Trees, graphs, disjoint sets, and shortest paths.
@dataclass
class TreeNode:
    value: int
    left: Optional["TreeNode"] = None
    right: Optional["TreeNode"] = None


def bst_insert(root: Optional[TreeNode], value: int) -> TreeNode:
    if root is None: return TreeNode(value)
    if value < root.value: root.left = bst_insert(root.left, value)
    elif value > root.value: root.right = bst_insert(root.right, value)
    return root


def bst_inorder(root: Optional[TreeNode]) -> list[int]:
    if root is None: return []
    return bst_inorder(root.left) + [root.value] + bst_inorder(root.right)


def tree_levels(root: Optional[TreeNode]) -> list[list[int]]:
    if root is None: return []
    levels: list[list[int]] = []
    pending: deque[TreeNode] = deque([root])
    while pending:
        level: list[int] = []
        for _ in range(len(pending)):
            node = pending.popleft(); level.append(node.value)
            if node.left: pending.append(node.left)
            if node.right: pending.append(node.right)
        levels.append(level)
    return levels


def breadth_first(graph: Sequence[Sequence[int]], start: int) -> list[int]:
    if not 0 <= start < len(graph): raise IndexError("start vertex outside graph")
    order: list[int] = []
    visited = {start}
    pending = deque([start])
    while pending:
        vertex = pending.popleft(); order.append(vertex)
        for neighbor in graph[vertex]:
            if not 0 <= neighbor < len(graph): raise IndexError("neighbor outside graph")
            if neighbor not in visited: visited.add(neighbor); pending.append(neighbor)
    return order


def depth_first(graph: Sequence[Sequence[int]], start: int) -> list[int]:
    visited: set[int] = set()
    order: list[int] = []
    def visit(vertex: int) -> None:
        visited.add(vertex); order.append(vertex)
        for neighbor in graph[vertex]:
            if neighbor not in visited: visit(neighbor)
    visit(start)
    return order


class DisjointSet:
    def __init__(self, count: int) -> None:
        if count < 0: raise ValueError("count cannot be negative")
        self.parent = list(range(count))
        self.rank = [0] * count
    def find(self, item: int) -> int:
        if self.parent[item] != item: self.parent[item] = self.find(self.parent[item])
        return self.parent[item]
    def union(self, left: int, right: int) -> bool:
        left, right = self.find(left), self.find(right)
        if left == right: return False
        if self.rank[left] < self.rank[right]: left, right = right, left
        self.parent[right] = left
        if self.rank[left] == self.rank[right]: self.rank[left] += 1
        return True


def dijkstra(graph: Sequence[Sequence[tuple[int, int]]], source: int) -> list[float]:
    if not 0 <= source < len(graph): raise IndexError("source outside graph")
    distance = [float("inf")] * len(graph)
    distance[source] = 0
    pending = [(0, source)]
    while pending:
        cost, vertex = heappop(pending)
        if cost != distance[vertex]: continue
        for neighbor, weight in graph[vertex]:
            if weight < 0: raise ValueError("Dijkstra requires nonnegative weights")
            candidate = cost + weight
            if candidate < distance[neighbor]: distance[neighbor] = candidate; heappush(pending, (candidate, neighbor))
    return distance


def topological_sort(graph: Sequence[Sequence[int]]) -> list[int]:
    indegree = [0] * len(graph)
    for neighbors in graph:
        for neighbor in neighbors: indegree[neighbor] += 1
    ready = deque(index for index, degree in enumerate(indegree) if degree == 0)
    order: list[int] = []
    while ready:
        vertex = ready.popleft(); order.append(vertex)
        for neighbor in graph[vertex]:
            indegree[neighbor] -= 1
            if indegree[neighbor] == 0: ready.append(neighbor)
    if len(order) != len(graph): raise ValueError("directed graph contains a cycle")
    return order


# 09. Dynamic programming and greedy solutions.
def climb_stairs(steps: int) -> int:
    if steps < 0: raise ValueError("steps cannot be negative")
    one_back = two_back = 1
    for _ in range(steps): one_back, two_back = one_back + two_back, one_back
    return two_back


def minimum_coins(coins: Sequence[int], amount: int) -> int:
    if amount < 0 or any(coin <= 0 for coin in coins): raise ValueError("invalid amount or coin")
    best = [amount + 1] * (amount + 1); best[0] = 0
    for value in range(1, amount + 1):
        for coin in coins:
            if coin <= value: best[value] = min(best[value], best[value - coin] + 1)
    return -1 if best[amount] > amount else best[amount]


def longest_common_subsequence(first: str, second: str) -> int:
    previous = [0] * (len(second) + 1)
    for left in first:
        current = [0]
        for index, right in enumerate(second, 1):
            current.append(previous[index - 1] + 1 if left == right
                           else max(previous[index], current[index - 1]))
        previous = current
    return previous[-1]


def edit_distance(first: str, second: str) -> int:
    previous = list(range(len(second) + 1))
    for row, left in enumerate(first, 1):
        current = [row]
        for column, right in enumerate(second, 1):
            current.append(min(previous[column] + 1, current[column - 1] + 1,
                               previous[column - 1] + (left != right)))
        previous = current
    return previous[-1]


def lis_length(values: Sequence[int]) -> int:
    tails: list[int] = []
    for value in values:
        position = lower_bound(tails, value)
        if position == len(tails): tails.append(value)
        else: tails[position] = value
    return len(tails)


def knapsack_01(weights: Sequence[int], values: Sequence[int], capacity: int) -> int:
    if len(weights) != len(values) or capacity < 0: raise ValueError("invalid knapsack input")
    best = [0] * (capacity + 1)
    for weight, value in zip(weights, values):
        if weight < 0: raise ValueError("weight cannot be negative")
        for room in range(capacity, weight - 1, -1):
            best[room] = max(best[room], best[room - weight] + value)
    return best[capacity]


def maximum_non_adjacent_sum(values: Sequence[int]) -> int:
    two_back = one_back = 0
    for value in values:
        two_back, one_back = one_back, max(one_back, two_back + value)
    return one_back


# 10. OOP, dataclasses, iterators, decorators, and applied problems.
@dataclass
class Student:
    name: str
    marks: list[float] = field(default_factory=list)
    def __post_init__(self) -> None:
        if not self.name.strip(): raise ValueError("name cannot be empty")
        if any(not 0 <= mark <= 100 for mark in self.marks): raise ValueError("marks outside 0..100")
    @property
    def average(self) -> float:
        return sum(self.marks) / len(self.marks) if self.marks else 0.0
    @property
    def grade(self) -> str:
        return grade_for(self.average)


@dataclass
class Account:
    owner: str
    balance_cents: int = 0
    def deposit(self, cents: int) -> None:
        if cents <= 0: raise ValueError("deposit must be positive")
        self.balance_cents += cents
    def withdraw(self, cents: int) -> bool:
        if cents <= 0 or cents > self.balance_cents: return False
        self.balance_cents -= cents
        return True


@dataclass(frozen=True)
class Point:
    x: float
    y: float
    def distance_to(self, other: "Point") -> float:
        return sqrt((self.x - other.x) ** 2 + (self.y - other.y) ** 2)


class Inventory:
    def __init__(self) -> None:
        self._products: dict[str, dict[str, int | str]] = {}
    def add(self, sku: str, name: str, quantity: int, price_cents: int) -> None:
        if sku in self._products: raise ValueError("duplicate SKU")
        if quantity < 0 or price_cents < 0: raise ValueError("negative product value")
        self._products[sku] = {"name": name, "quantity": quantity, "price_cents": price_cents}
    def sell(self, sku: str, quantity: int) -> bool:
        if quantity <= 0 or sku not in self._products: return False
        available = int(self._products[sku]["quantity"])
        if quantity > available: return False
        self._products[sku]["quantity"] = available - quantity
        return True


def csv_escape(field_text: str) -> str:
    if any(character in field_text for character in ',"\r\n'):
        return '"' + field_text.replace('"', '""') + '"'
    return field_text


def csv_row(fields: Sequence[str]) -> str:
    return ",".join(csv_escape(value) for value in fields)


def select_non_overlapping(intervals: Sequence[tuple[int, int]]) -> list[tuple[int, int]]:
    if any(start >= end for start, end in intervals): raise ValueError("invalid interval")
    result: list[tuple[int, int]] = []
    for interval in sorted(intervals, key=lambda item: item[1]):
        if not result or interval[0] >= result[-1][1]: result.append(interval)
    return result


def retry_delays(attempts: int, base: int, cap: int) -> list[int]:
    if attempts < 0 or base < 0 or cap < 0: raise ValueError("values must be nonnegative")
    delays: list[int] = []
    delay = base
    for _ in range(attempts):
        delays.append(min(delay, cap))
        delay = min(delay * 2, cap)
    return delays


def read_words(path: Path) -> Counter[str]:
    with path.open(encoding="utf-8") as source:
        return Counter(word.casefold() for line in source for word in line.split())


def demo_basics() -> None:
    print(f"42 is {parity(42)}; leap(2024)={is_leap_year(2024)}; grade(86)={grade_for(86)}")
    print("triangle:", triangle_kind(3, 4, 5), "sum 1..100:", arithmetic_sum(1, 100))


def demo_math() -> None:
    print("gcd(48,18)=", gcd_iterative(48, 18), "prime(97)=", is_prime(97))
    print("F(40)=", fibonacci_iterative(40), "factors(360)=", prime_factors(360))


def demo_sequences() -> None:
    values = [4, 0, 7, 2, 0, 9]
    print("move zeroes:", move_zeroes(values), "two sum:", two_sum(values, 11))
    print("spiral:", spiral_order([[1, 2, 3], [4, 5, 6], [7, 8, 9]]))


def demo_strings() -> None:
    print("relaxed palindrome:", relaxed_palindrome("A man, a plan, a canal: Panama"))
    print("longest unique:", longest_unique_substring("abrkaabcdefghijjxxx"))
    print("encoded:", run_length_encode("aaabbc"), "words:", word_report("Hi hi!"))


def demo_algorithms() -> None:
    sample = [8, 3, 1, 9, 4, 3]
    print("merge sort:", merge_sort(sample), "quick sort:", quick_sort(sample))
    print("window maximum:", sliding_window_maximum([1, 3, -1, -3, 5, 3, 6, 7], 3))
    print("LCS:", longest_common_subsequence("stone", "longest"))


def demo_oop() -> None:
    student = Student("Mira", [92, 86, 94])
    account = Account("Mira", 10000)
    account.withdraw(2500)
    print(student.name, student.average, student.grade, "account cents:", account.balance_cents)


# 11. Practice bank. Each source prompt yields implementation and test/refinement work.
PRACTICE_QUESTIONS: tuple[dict[str, str], ...] = (
    {
        'id': 'PY-001',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Classify a number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: if-else chain',
        'sample': '-8',
        'expected': 'negative',
        'extension': 'Then try: Add zero and positive cases.',
    },
    {
        'id': 'PY-002',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Classify a number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: if-else chain',
        'sample': 'Start with -8; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Add zero and positive cases.',
    },
    {
        'id': 'PY-003',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Classify a number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sign arithmetic',
        'sample': '-8',
        'expected': 'negative',
        'extension': 'Then try: Add zero and positive cases.',
    },
    {
        'id': 'PY-004',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Classify a number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sign arithmetic',
        'sample': 'Start with -8; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Add zero and positive cases.',
    },
    {
        'id': 'PY-005',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Leap year',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: divisibility rules',
        'sample': '2000',
        'expected': 'true',
        'extension': 'Then try: Check 1900 and 2024.',
    },
    {
        'id': 'PY-006',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Leap year',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: divisibility rules',
        'sample': 'Start with 2000; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Check 1900 and 2024.',
    },
    {
        'id': 'PY-007',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Leap year',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: helper predicate',
        'sample': '2000',
        'expected': 'true',
        'extension': 'Then try: Check 1900 and 2024.',
    },
    {
        'id': 'PY-008',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Leap year',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: helper predicate',
        'sample': 'Start with 2000; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Check 1900 and 2024.',
    },
    {
        'id': 'PY-009',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Triangle classification',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: ordered conditions',
        'sample': '3 3 5',
        'expected': 'isosceles',
        'extension': 'Then try: Reject impossible side lengths.',
    },
    {
        'id': 'PY-010',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Triangle classification',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: ordered conditions',
        'sample': 'Start with 3 3 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject impossible side lengths.',
    },
    {
        'id': 'PY-011',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Triangle classification',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort the three sides',
        'sample': '3 3 5',
        'expected': 'isosceles',
        'extension': 'Then try: Reject impossible side lengths.',
    },
    {
        'id': 'PY-012',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Triangle classification',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort the three sides',
        'sample': 'Start with 3 3 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject impossible side lengths.',
    },
    {
        'id': 'PY-013',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Grade report',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: if-else ladder',
        'sample': '84',
        'expected': 'B',
        'extension': 'Then try: Define boundary behavior at 40, 60, 70, 80, and 90.',
    },
    {
        'id': 'PY-014',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Grade report',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: if-else ladder',
        'sample': 'Start with 84; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define boundary behavior at 40, 60, 70, 80, and 90.',
    },
    {
        'id': 'PY-015',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Grade report',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: threshold search',
        'sample': '84',
        'expected': 'B',
        'extension': 'Then try: Define boundary behavior at 40, 60, 70, 80, and 90.',
    },
    {
        'id': 'PY-016',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Grade report',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: threshold search',
        'sample': 'Start with 84; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define boundary behavior at 40, 60, 70, 80, and 90.',
    },
    {
        'id': 'PY-017',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Electricity bill',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: unit-by-unit loop',
        'sample': '120',
        'expected': 'tiered total',
        'extension': 'Then try: Use rates 5, 7, and 10 cents per unit across stated tiers.',
    },
    {
        'id': 'PY-018',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Electricity bill',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: unit-by-unit loop',
        'sample': 'Start with 120; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use rates 5, 7, and 10 cents per unit across stated tiers.',
    },
    {
        'id': 'PY-019',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Electricity bill',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: cumulative tier formula',
        'sample': '120',
        'expected': 'tiered total',
        'extension': 'Then try: Use rates 5, 7, and 10 cents per unit across stated tiers.',
    },
    {
        'id': 'PY-020',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Electricity bill',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: cumulative tier formula',
        'sample': 'Start with 120; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use rates 5, 7, and 10 cents per unit across stated tiers.',
    },
    {
        'id': 'PY-021',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Convert seconds',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: repeated division',
        'sample': '3661',
        'expected': '1 1 1',
        'extension': 'Then try: Reject negative duration.',
    },
    {
        'id': 'PY-022',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Convert seconds',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: repeated division',
        'sample': 'Start with 3661; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject negative duration.',
    },
    {
        'id': 'PY-023',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Convert seconds',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: quotient and remainder',
        'sample': '3661',
        'expected': '1 1 1',
        'extension': 'Then try: Reject negative duration.',
    },
    {
        'id': 'PY-024',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Convert seconds',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: quotient and remainder',
        'sample': 'Start with 3661; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject negative duration.',
    },
    {
        'id': 'PY-025',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Swap without helper',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: temporary variable',
        'sample': '4 9',
        'expected': '9 4',
        'extension': 'Then try: Compare temporary, arithmetic, and XOR swaps.',
    },
    {
        'id': 'PY-026',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Swap without helper',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: temporary variable',
        'sample': 'Start with 4 9; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Compare temporary, arithmetic, and XOR swaps.',
    },
    {
        'id': 'PY-027',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Swap without helper',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: structured binding with std::swap',
        'sample': '4 9',
        'expected': '9 4',
        'extension': 'Then try: Compare temporary, arithmetic, and XOR swaps.',
    },
    {
        'id': 'PY-028',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Swap without helper',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: structured binding with std::swap',
        'sample': 'Start with 4 9; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Compare temporary, arithmetic, and XOR swaps.',
    },
    {
        'id': 'PY-029',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Implement: Calendar weekday',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: count days from epoch',
        'sample': '2024 1 1',
        'expected': 'Monday',
        'extension': 'Then try: Validate month length and leap February.',
    },
    {
        'id': 'PY-030',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Test and refine: Calendar weekday',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: count days from epoch',
        'sample': 'Start with 2024 1 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate month length and leap February.',
    },
    {
        'id': 'PY-031',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Implement: Calendar weekday',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Zeller congruence',
        'sample': '2024 1 1',
        'expected': 'Monday',
        'extension': 'Then try: Validate month length and leap February.',
    },
    {
        'id': 'PY-032',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Test and refine: Calendar weekday',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Zeller congruence',
        'sample': 'Start with 2024 1 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate month length and leap February.',
    },
    {
        'id': 'PY-033',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Implement: Quadratic roots',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: direct discriminant cases',
        'sample': '1 -3 2',
        'expected': '1 2',
        'extension': 'Then try: Handle linear and complex cases in a documented way.',
    },
    {
        'id': 'PY-034',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Test and refine: Quadratic roots',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: direct discriminant cases',
        'sample': 'Start with 1 -3 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle linear and complex cases in a documented way.',
    },
    {
        'id': 'PY-035',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Implement: Quadratic roots',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stable q-formula',
        'sample': '1 -3 2',
        'expected': '1 2',
        'extension': 'Then try: Handle linear and complex cases in a documented way.',
    },
    {
        'id': 'PY-036',
        'topic': 'Basics',
        'level': 'Medium',
        'title': 'Test and refine: Quadratic roots',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stable q-formula',
        'sample': 'Start with 1 -3 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle linear and complex cases in a documented way.',
    },
    {
        'id': 'PY-037',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Menu calculator',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: switch statement',
        'sample': '8 / 2',
        'expected': '4',
        'extension': 'Then try: Return no value for invalid operator or zero divisor.',
    },
    {
        'id': 'PY-038',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Menu calculator',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: switch statement',
        'sample': 'Start with 8 / 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return no value for invalid operator or zero divisor.',
    },
    {
        'id': 'PY-039',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Implement: Menu calculator',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: operation dispatch map',
        'sample': '8 / 2',
        'expected': '4',
        'extension': 'Then try: Return no value for invalid operator or zero divisor.',
    },
    {
        'id': 'PY-040',
        'topic': 'Basics',
        'level': 'Easy',
        'title': 'Test and refine: Menu calculator',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: operation dispatch map',
        'sample': 'Start with 8 / 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return no value for invalid operator or zero divisor.',
    },
    {
        'id': 'PY-041',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Prime test',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: test every divisor',
        'sample': '97',
        'expected': 'true',
        'extension': 'Then try: Handle values below two.',
    },
    {
        'id': 'PY-042',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Prime test',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: test every divisor',
        'sample': 'Start with 97; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle values below two.',
    },
    {
        'id': 'PY-043',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Prime test',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: test odd divisors through sqrt',
        'sample': '97',
        'expected': 'true',
        'extension': 'Then try: Handle values below two.',
    },
    {
        'id': 'PY-044',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Prime test',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: test odd divisors through sqrt',
        'sample': 'Start with 97; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle values below two.',
    },
    {
        'id': 'PY-045',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: GCD',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: repeated subtraction',
        'sample': '48 18',
        'expected': '6',
        'extension': 'Then try: Support zero arguments.',
    },
    {
        'id': 'PY-046',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: GCD',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: repeated subtraction',
        'sample': 'Start with 48 18; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support zero arguments.',
    },
    {
        'id': 'PY-047',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: GCD',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Euclid remainder',
        'sample': '48 18',
        'expected': '6',
        'extension': 'Then try: Support zero arguments.',
    },
    {
        'id': 'PY-048',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: GCD',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Euclid remainder',
        'sample': 'Start with 48 18; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support zero arguments.',
    },
    {
        'id': 'PY-049',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: LCM',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: factor pairs',
        'sample': '12 18',
        'expected': '36',
        'extension': 'Then try: Avoid overflow before multiplication.',
    },
    {
        'id': 'PY-050',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: LCM',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: factor pairs',
        'sample': 'Start with 12 18; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid overflow before multiplication.',
    },
    {
        'id': 'PY-051',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: LCM',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: divide by gcd first',
        'sample': '12 18',
        'expected': '36',
        'extension': 'Then try: Avoid overflow before multiplication.',
    },
    {
        'id': 'PY-052',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: LCM',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: divide by gcd first',
        'sample': 'Start with 12 18; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid overflow before multiplication.',
    },
    {
        'id': 'PY-053',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Factorial',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive definition',
        'sample': '5',
        'expected': '120',
        'extension': 'Then try: Report overflow rather than wrapping.',
    },
    {
        'id': 'PY-054',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Factorial',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive definition',
        'sample': 'Start with 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Report overflow rather than wrapping.',
    },
    {
        'id': 'PY-055',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Factorial',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: checked iterative product',
        'sample': '5',
        'expected': '120',
        'extension': 'Then try: Report overflow rather than wrapping.',
    },
    {
        'id': 'PY-056',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Factorial',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: checked iterative product',
        'sample': 'Start with 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Report overflow rather than wrapping.',
    },
    {
        'id': 'PY-057',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Fibonacci term',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: plain recursion',
        'sample': '10',
        'expected': '55',
        'extension': 'Then try: Explain overflow limits in the API contract.',
    },
    {
        'id': 'PY-058',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Fibonacci term',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: plain recursion',
        'sample': 'Start with 10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Explain overflow limits in the API contract.',
    },
    {
        'id': 'PY-059',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Fibonacci term',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: iterative two-value state',
        'sample': '10',
        'expected': '55',
        'extension': 'Then try: Explain overflow limits in the API contract.',
    },
    {
        'id': 'PY-060',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Fibonacci term',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: iterative two-value state',
        'sample': 'Start with 10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Explain overflow limits in the API contract.',
    },
    {
        'id': 'PY-061',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Armstrong number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: string digit traversal',
        'sample': '153',
        'expected': 'true',
        'extension': 'Then try: Count digits before summing powers.',
    },
    {
        'id': 'PY-062',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Armstrong number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: string digit traversal',
        'sample': 'Start with 153; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Count digits before summing powers.',
    },
    {
        'id': 'PY-063',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Armstrong number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: numeric digit extraction',
        'sample': '153',
        'expected': 'true',
        'extension': 'Then try: Count digits before summing powers.',
    },
    {
        'id': 'PY-064',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Armstrong number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: numeric digit extraction',
        'sample': 'Start with 153; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Count digits before summing powers.',
    },
    {
        'id': 'PY-065',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Perfect number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: enumerate all smaller divisors',
        'sample': '28',
        'expected': 'true',
        'extension': 'Then try: Exclude the number itself from proper divisors.',
    },
    {
        'id': 'PY-066',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Perfect number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: enumerate all smaller divisors',
        'sample': 'Start with 28; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Exclude the number itself from proper divisors.',
    },
    {
        'id': 'PY-067',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Perfect number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: paired divisor scan',
        'sample': '28',
        'expected': 'true',
        'extension': 'Then try: Exclude the number itself from proper divisors.',
    },
    {
        'id': 'PY-068',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Perfect number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: paired divisor scan',
        'sample': 'Start with 28; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Exclude the number itself from proper divisors.',
    },
    {
        'id': 'PY-069',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Decimal to binary',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: repeated division',
        'sample': '13',
        'expected': '1101',
        'extension': 'Then try: Represent zero correctly.',
    },
    {
        'id': 'PY-070',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Decimal to binary',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: repeated division',
        'sample': 'Start with 13; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Represent zero correctly.',
    },
    {
        'id': 'PY-071',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Implement: Decimal to binary',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: bit extraction',
        'sample': '13',
        'expected': '1101',
        'extension': 'Then try: Represent zero correctly.',
    },
    {
        'id': 'PY-072',
        'topic': 'Math',
        'level': 'Easy',
        'title': 'Test and refine: Decimal to binary',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: bit extraction',
        'sample': 'Start with 13; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Represent zero correctly.',
    },
    {
        'id': 'PY-073',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Implement: Pascal row',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: build all preceding rows',
        'sample': '4',
        'expected': '1 4 6 4 1',
        'extension': 'Then try: Avoid floating-point binomial coefficients.',
    },
    {
        'id': 'PY-074',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Test and refine: Pascal row',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: build all preceding rows',
        'sample': 'Start with 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid floating-point binomial coefficients.',
    },
    {
        'id': 'PY-075',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Implement: Pascal row',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: update a single row in place',
        'sample': '4',
        'expected': '1 4 6 4 1',
        'extension': 'Then try: Avoid floating-point binomial coefficients.',
    },
    {
        'id': 'PY-076',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Test and refine: Pascal row',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: update a single row in place',
        'sample': 'Start with 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid floating-point binomial coefficients.',
    },
    {
        'id': 'PY-077',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Implement: Count trailing zeroes',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: count factors of five',
        'sample': '100',
        'expected': '24',
        'extension': 'Then try: Do not construct n factorial.',
    },
    {
        'id': 'PY-078',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Test and refine: Count trailing zeroes',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: count factors of five',
        'sample': 'Start with 100; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not construct n factorial.',
    },
    {
        'id': 'PY-079',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Implement: Count trailing zeroes',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sum powers of five',
        'sample': '100',
        'expected': '24',
        'extension': 'Then try: Do not construct n factorial.',
    },
    {
        'id': 'PY-080',
        'topic': 'Math',
        'level': 'Medium',
        'title': 'Test and refine: Count trailing zeroes',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sum powers of five',
        'sample': 'Start with 100; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not construct n factorial.',
    },
    {
        'id': 'PY-081',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Palindrome',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: reverse and compare',
        'sample': 'level',
        'expected': 'true',
        'extension': 'Then try: Decide whether whitespace is significant.',
    },
    {
        'id': 'PY-082',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Palindrome',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: reverse and compare',
        'sample': 'Start with level; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Decide whether whitespace is significant.',
    },
    {
        'id': 'PY-083',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Palindrome',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: two pointers',
        'sample': 'level',
        'expected': 'true',
        'extension': 'Then try: Decide whether whitespace is significant.',
    },
    {
        'id': 'PY-084',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Palindrome',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: two pointers',
        'sample': 'Start with level; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Decide whether whitespace is significant.',
    },
    {
        'id': 'PY-085',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Case-insensitive palindrome',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: normalize then reverse',
        'sample': 'A man, a plan, a canal: Panama',
        'expected': 'true',
        'extension': 'Then try: Ignore punctuation and spaces.',
    },
    {
        'id': 'PY-086',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Case-insensitive palindrome',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: normalize then reverse',
        'sample': 'Start with A man, a plan, a canal: Panama; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Ignore punctuation and spaces.',
    },
    {
        'id': 'PY-087',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Case-insensitive palindrome',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: two filtered pointers',
        'sample': 'A man, a plan, a canal: Panama',
        'expected': 'true',
        'extension': 'Then try: Ignore punctuation and spaces.',
    },
    {
        'id': 'PY-088',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Case-insensitive palindrome',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: two filtered pointers',
        'sample': 'Start with A man, a plan, a canal: Panama; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Ignore punctuation and spaces.',
    },
    {
        'id': 'PY-089',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Anagram check',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort copies',
        'sample': 'listen silent',
        'expected': 'true',
        'extension': 'Then try: Support repeated characters.',
    },
    {
        'id': 'PY-090',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Anagram check',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort copies',
        'sample': 'Start with listen silent; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support repeated characters.',
    },
    {
        'id': 'PY-091',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Anagram check',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: frequency table',
        'sample': 'listen silent',
        'expected': 'true',
        'extension': 'Then try: Support repeated characters.',
    },
    {
        'id': 'PY-092',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Anagram check',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: frequency table',
        'sample': 'Start with listen silent; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support repeated characters.',
    },
    {
        'id': 'PY-093',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: First unique character',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: nested scan',
        'sample': 'swiss',
        'expected': 'w',
        'extension': 'Then try: Return empty when no unique character exists.',
    },
    {
        'id': 'PY-094',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: First unique character',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: nested scan',
        'sample': 'Start with swiss; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty when no unique character exists.',
    },
    {
        'id': 'PY-095',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: First unique character',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: count then scan',
        'sample': 'swiss',
        'expected': 'w',
        'extension': 'Then try: Return empty when no unique character exists.',
    },
    {
        'id': 'PY-096',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: First unique character',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: count then scan',
        'sample': 'Start with swiss; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty when no unique character exists.',
    },
    {
        'id': 'PY-097',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Reverse words',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: tokenize and reverse',
        'sample': 'one two three',
        'expected': 'three two one',
        'extension': 'Then try: Collapse repeated whitespace.',
    },
    {
        'id': 'PY-098',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Reverse words',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: tokenize and reverse',
        'sample': 'Start with one two three; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Collapse repeated whitespace.',
    },
    {
        'id': 'PY-099',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Reverse words',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: reverse ranges in place',
        'sample': 'one two three',
        'expected': 'three two one',
        'extension': 'Then try: Collapse repeated whitespace.',
    },
    {
        'id': 'PY-100',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Reverse words',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: reverse ranges in place',
        'sample': 'Start with one two three; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Collapse repeated whitespace.',
    },
    {
        'id': 'PY-101',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Implement: Run-length encoding',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: scan each run',
        'sample': 'aaabbc',
        'expected': 'a3b2c1',
        'extension': 'Then try: Preserve a run count of one or omit it consistently.',
    },
    {
        'id': 'PY-102',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Test and refine: Run-length encoding',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: scan each run',
        'sample': 'Start with aaabbc; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve a run count of one or omit it consistently.',
    },
    {
        'id': 'PY-103',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Implement: Run-length encoding',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stream output during scan',
        'sample': 'aaabbc',
        'expected': 'a3b2c1',
        'extension': 'Then try: Preserve a run count of one or omit it consistently.',
    },
    {
        'id': 'PY-104',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Test and refine: Run-length encoding',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stream output during scan',
        'sample': 'Start with aaabbc; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve a run count of one or omit it consistently.',
    },
    {
        'id': 'PY-105',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Implement: Longest unique substring',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: enumerate substrings',
        'sample': 'abcabcbb',
        'expected': '3',
        'extension': 'Then try: Return zero for empty input.',
    },
    {
        'id': 'PY-106',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Test and refine: Longest unique substring',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: enumerate substrings',
        'sample': 'Start with abcabcbb; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return zero for empty input.',
    },
    {
        'id': 'PY-107',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Implement: Longest unique substring',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sliding window with last positions',
        'sample': 'abcabcbb',
        'expected': '3',
        'extension': 'Then try: Return zero for empty input.',
    },
    {
        'id': 'PY-108',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Test and refine: Longest unique substring',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sliding window with last positions',
        'sample': 'Start with abcabcbb; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return zero for empty input.',
    },
    {
        'id': 'PY-109',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: String rotation',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: try every offset',
        'sample': 'waterbottle erbottlewat',
        'expected': 'true',
        'extension': 'Then try: Require equal lengths.',
    },
    {
        'id': 'PY-110',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: String rotation',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: try every offset',
        'sample': 'Start with waterbottle erbottlewat; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Require equal lengths.',
    },
    {
        'id': 'PY-111',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: String rotation',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: search b inside a+a',
        'sample': 'waterbottle erbottlewat',
        'expected': 'true',
        'extension': 'Then try: Require equal lengths.',
    },
    {
        'id': 'PY-112',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: String rotation',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: search b inside a+a',
        'sample': 'Start with waterbottle erbottlewat; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Require equal lengths.',
    },
    {
        'id': 'PY-113',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Common prefix',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: shrink against each word',
        'sample': 'flower flow flight',
        'expected': 'fl',
        'extension': 'Then try: Handle empty input and an empty member.',
    },
    {
        'id': 'PY-114',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Common prefix',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: shrink against each word',
        'sample': 'Start with flower flow flight; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle empty input and an empty member.',
    },
    {
        'id': 'PY-115',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Common prefix',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort then compare endpoints',
        'sample': 'flower flow flight',
        'expected': 'fl',
        'extension': 'Then try: Handle empty input and an empty member.',
    },
    {
        'id': 'PY-116',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Common prefix',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort then compare endpoints',
        'sample': 'Start with flower flow flight; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle empty input and an empty member.',
    },
    {
        'id': 'PY-117',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Implement: Substring search',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: check every start',
        'sample': 'aaaa aa',
        'expected': '0 1 2',
        'extension': 'Then try: Define empty-pattern behavior.',
    },
    {
        'id': 'PY-118',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Test and refine: Substring search',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: check every start',
        'sample': 'Start with aaaa aa; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define empty-pattern behavior.',
    },
    {
        'id': 'PY-119',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Implement: Substring search',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: KMP prefix table',
        'sample': 'aaaa aa',
        'expected': '0 1 2',
        'extension': 'Then try: Define empty-pattern behavior.',
    },
    {
        'id': 'PY-120',
        'topic': 'Strings',
        'level': 'Medium',
        'title': 'Test and refine: Substring search',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: KMP prefix table',
        'sample': 'Start with aaaa aa; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define empty-pattern behavior.',
    },
    {
        'id': 'PY-121',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Balanced brackets',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: repeated erase adjacent pairs',
        'sample': '{[()]}',
        'expected': 'true',
        'extension': 'Then try: Reject mismatched bracket types.',
    },
    {
        'id': 'PY-122',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Balanced brackets',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: repeated erase adjacent pairs',
        'sample': 'Start with {[()]}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject mismatched bracket types.',
    },
    {
        'id': 'PY-123',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Implement: Balanced brackets',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stack expected closers',
        'sample': '{[()]}',
        'expected': 'true',
        'extension': 'Then try: Reject mismatched bracket types.',
    },
    {
        'id': 'PY-124',
        'topic': 'Strings',
        'level': 'Easy',
        'title': 'Test and refine: Balanced brackets',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stack expected closers',
        'sample': 'Start with {[()]}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject mismatched bracket types.',
    },
    {
        'id': 'PY-125',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Second distinct maximum',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort unique copy',
        'sample': '5 5 2 9',
        'expected': '5',
        'extension': 'Then try: Return empty with fewer than two distinct values.',
    },
    {
        'id': 'PY-126',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Second distinct maximum',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort unique copy',
        'sample': 'Start with 5 5 2 9; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty with fewer than two distinct values.',
    },
    {
        'id': 'PY-127',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Second distinct maximum',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: track two candidates',
        'sample': '5 5 2 9',
        'expected': '5',
        'extension': 'Then try: Return empty with fewer than two distinct values.',
    },
    {
        'id': 'PY-128',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Second distinct maximum',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: track two candidates',
        'sample': 'Start with 5 5 2 9; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty with fewer than two distinct values.',
    },
    {
        'id': 'PY-129',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Move zeroes',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stable partition',
        'sample': '0 1 0 3 12',
        'expected': '1 3 12 0 0',
        'extension': 'Then try: Preserve nonzero relative order.',
    },
    {
        'id': 'PY-130',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Move zeroes',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stable partition',
        'sample': 'Start with 0 1 0 3 12; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve nonzero relative order.',
    },
    {
        'id': 'PY-131',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Move zeroes',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: write index then fill tail',
        'sample': '0 1 0 3 12',
        'expected': '1 3 12 0 0',
        'extension': 'Then try: Preserve nonzero relative order.',
    },
    {
        'id': 'PY-132',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Move zeroes',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: write index then fill tail',
        'sample': 'Start with 0 1 0 3 12; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve nonzero relative order.',
    },
    {
        'id': 'PY-133',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Rotate array',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: temporary buffer',
        'sample': '1 2 3 4 5; k=2',
        'expected': '4 5 1 2 3',
        'extension': 'Then try: Handle empty vector and k larger than size.',
    },
    {
        'id': 'PY-134',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Rotate array',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: temporary buffer',
        'sample': 'Start with 1 2 3 4 5; k=2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle empty vector and k larger than size.',
    },
    {
        'id': 'PY-135',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Rotate array',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: three reversals',
        'sample': '1 2 3 4 5; k=2',
        'expected': '4 5 1 2 3',
        'extension': 'Then try: Handle empty vector and k larger than size.',
    },
    {
        'id': 'PY-136',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Rotate array',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: three reversals',
        'sample': 'Start with 1 2 3 4 5; k=2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle empty vector and k larger than size.',
    },
    {
        'id': 'PY-137',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Two sum',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: nested pairs',
        'sample': '2 7 11 15; 9',
        'expected': 'indices 0 1',
        'extension': 'Then try: Return indices and define duplicate handling.',
    },
    {
        'id': 'PY-138',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Two sum',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: nested pairs',
        'sample': 'Start with 2 7 11 15; 9; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return indices and define duplicate handling.',
    },
    {
        'id': 'PY-139',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Two sum',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: hash complement lookup',
        'sample': '2 7 11 15; 9',
        'expected': 'indices 0 1',
        'extension': 'Then try: Return indices and define duplicate handling.',
    },
    {
        'id': 'PY-140',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Two sum',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: hash complement lookup',
        'sample': 'Start with 2 7 11 15; 9; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return indices and define duplicate handling.',
    },
    {
        'id': 'PY-141',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Maximum subarray',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: enumerate all ranges',
        'sample': '-2 1 -3 4 -1 2 1 -5 4',
        'expected': '6',
        'extension': 'Then try: Support all-negative input.',
    },
    {
        'id': 'PY-142',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Maximum subarray',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: enumerate all ranges',
        'sample': 'Start with -2 1 -3 4 -1 2 1 -5 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support all-negative input.',
    },
    {
        'id': 'PY-143',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Maximum subarray',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Kadane state',
        'sample': '-2 1 -3 4 -1 2 1 -5 4',
        'expected': '6',
        'extension': 'Then try: Support all-negative input.',
    },
    {
        'id': 'PY-144',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Maximum subarray',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Kadane state',
        'sample': 'Start with -2 1 -3 4 -1 2 1 -5 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support all-negative input.',
    },
    {
        'id': 'PY-145',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Product except self',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: prefix and suffix arrays',
        'sample': '1 2 3 4',
        'expected': '24 12 8 6',
        'extension': 'Then try: Do not divide by elements.',
    },
    {
        'id': 'PY-146',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Product except self',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: prefix and suffix arrays',
        'sample': 'Start with 1 2 3 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not divide by elements.',
    },
    {
        'id': 'PY-147',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Product except self',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: one result buffer with two passes',
        'sample': '1 2 3 4',
        'expected': '24 12 8 6',
        'extension': 'Then try: Do not divide by elements.',
    },
    {
        'id': 'PY-148',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Product except self',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: one result buffer with two passes',
        'sample': 'Start with 1 2 3 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not divide by elements.',
    },
    {
        'id': 'PY-149',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Merge sorted vectors',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: append then sort',
        'sample': '1 3 5; 2 4 6',
        'expected': '1 2 3 4 5 6',
        'extension': 'Then try: Keep O(n+m) time.',
    },
    {
        'id': 'PY-150',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Merge sorted vectors',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: append then sort',
        'sample': 'Start with 1 3 5; 2 4 6; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Keep O(n+m) time.',
    },
    {
        'id': 'PY-151',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Merge sorted vectors',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: two pointers',
        'sample': '1 3 5; 2 4 6',
        'expected': '1 2 3 4 5 6',
        'extension': 'Then try: Keep O(n+m) time.',
    },
    {
        'id': 'PY-152',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Merge sorted vectors',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: two pointers',
        'sample': 'Start with 1 3 5; 2 4 6; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Keep O(n+m) time.',
    },
    {
        'id': 'PY-153',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Majority element',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: frequency map',
        'sample': '2 2 1 2 3 2 2',
        'expected': '2',
        'extension': 'Then try: Verify candidate occurs more than n/2 times.',
    },
    {
        'id': 'PY-154',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Majority element',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: frequency map',
        'sample': 'Start with 2 2 1 2 3 2 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Verify candidate occurs more than n/2 times.',
    },
    {
        'id': 'PY-155',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Majority element',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Boyer-Moore vote then verify',
        'sample': '2 2 1 2 3 2 2',
        'expected': '2',
        'extension': 'Then try: Verify candidate occurs more than n/2 times.',
    },
    {
        'id': 'PY-156',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Majority element',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Boyer-Moore vote then verify',
        'sample': 'Start with 2 2 1 2 3 2 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Verify candidate occurs more than n/2 times.',
    },
    {
        'id': 'PY-157',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Longest increasing run',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: compare every subrange',
        'sample': '1 2 3 2 4 5',
        'expected': '3',
        'extension': 'Then try: Run is contiguous.',
    },
    {
        'id': 'PY-158',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Longest increasing run',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: compare every subrange',
        'sample': 'Start with 1 2 3 2 4 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Run is contiguous.',
    },
    {
        'id': 'PY-159',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Longest increasing run',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: single forward scan',
        'sample': '1 2 3 2 4 5',
        'expected': '3',
        'extension': 'Then try: Run is contiguous.',
    },
    {
        'id': 'PY-160',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Longest increasing run',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: single forward scan',
        'sample': 'Start with 1 2 3 2 4 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Run is contiguous.',
    },
    {
        'id': 'PY-161',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Missing number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort and locate gap',
        'sample': '3 0 1',
        'expected': '2',
        'extension': 'Then try: Input holds unique values from [0,n].',
    },
    {
        'id': 'PY-162',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Missing number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort and locate gap',
        'sample': 'Start with 3 0 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Input holds unique values from [0,n].',
    },
    {
        'id': 'PY-163',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Missing number',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: XOR or arithmetic sum',
        'sample': '3 0 1',
        'expected': '2',
        'extension': 'Then try: Input holds unique values from [0,n].',
    },
    {
        'id': 'PY-164',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Missing number',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: XOR or arithmetic sum',
        'sample': 'Start with 3 0 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Input holds unique values from [0,n].',
    },
    {
        'id': 'PY-165',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Matrix transpose',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: nested copy loops',
        'sample': '1 2 / 3 4',
        'expected': '1 3 / 2 4',
        'extension': 'Then try: Validate rectangular dimensions.',
    },
    {
        'id': 'PY-166',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Matrix transpose',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: nested copy loops',
        'sample': 'Start with 1 2 / 3 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate rectangular dimensions.',
    },
    {
        'id': 'PY-167',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Matrix transpose',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: allocate output by dimensions',
        'sample': '1 2 / 3 4',
        'expected': '1 3 / 2 4',
        'extension': 'Then try: Validate rectangular dimensions.',
    },
    {
        'id': 'PY-168',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Matrix transpose',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: allocate output by dimensions',
        'sample': 'Start with 1 2 / 3 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate rectangular dimensions.',
    },
    {
        'id': 'PY-169',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Spiral matrix',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: visited-direction walk',
        'sample': '1 2 3 / 4 5 6',
        'expected': '1 2 3 6 5 4',
        'extension': 'Then try: Support one-row and one-column matrices.',
    },
    {
        'id': 'PY-170',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Spiral matrix',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: visited-direction walk',
        'sample': 'Start with 1 2 3 / 4 5 6; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support one-row and one-column matrices.',
    },
    {
        'id': 'PY-171',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Spiral matrix',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: four shrinking boundaries',
        'sample': '1 2 3 / 4 5 6',
        'expected': '1 2 3 6 5 4',
        'extension': 'Then try: Support one-row and one-column matrices.',
    },
    {
        'id': 'PY-172',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Spiral matrix',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: four shrinking boundaries',
        'sample': 'Start with 1 2 3 / 4 5 6; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Support one-row and one-column matrices.',
    },
    {
        'id': 'PY-173',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Set intersection',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: frequency map',
        'sample': '1 2 2 3; 2 2 4',
        'expected': '2 2',
        'extension': 'Then try: Define whether duplicate multiplicity is preserved.',
    },
    {
        'id': 'PY-174',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Set intersection',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: frequency map',
        'sample': 'Start with 1 2 2 3; 2 2 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define whether duplicate multiplicity is preserved.',
    },
    {
        'id': 'PY-175',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Set intersection',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort and two pointers',
        'sample': '1 2 2 3; 2 2 4',
        'expected': '2 2',
        'extension': 'Then try: Define whether duplicate multiplicity is preserved.',
    },
    {
        'id': 'PY-176',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Set intersection',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort and two pointers',
        'sample': 'Start with 1 2 2 3; 2 2 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define whether duplicate multiplicity is preserved.',
    },
    {
        'id': 'PY-177',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Best stock trade',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: try every pair',
        'sample': '7 1 5 3 6 4',
        'expected': '5',
        'extension': 'Then try: One buy then one later sell.',
    },
    {
        'id': 'PY-178',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Best stock trade',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: try every pair',
        'sample': 'Start with 7 1 5 3 6 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: One buy then one later sell.',
    },
    {
        'id': 'PY-179',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Implement: Best stock trade',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: track minimum prefix price',
        'sample': '7 1 5 3 6 4',
        'expected': '5',
        'extension': 'Then try: One buy then one later sell.',
    },
    {
        'id': 'PY-180',
        'topic': 'Arrays',
        'level': 'Easy',
        'title': 'Test and refine: Best stock trade',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: track minimum prefix price',
        'sample': 'Start with 7 1 5 3 6 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: One buy then one later sell.',
    },
    {
        'id': 'PY-181',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Equilibrium index',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sum both sides each index',
        'sample': '1 3 5 2 2',
        'expected': '2',
        'extension': 'Then try: Use zero-based indexing and define first match.',
    },
    {
        'id': 'PY-182',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Equilibrium index',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sum both sides each index',
        'sample': 'Start with 1 3 5 2 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use zero-based indexing and define first match.',
    },
    {
        'id': 'PY-183',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Implement: Equilibrium index',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: total sum and rolling left sum',
        'sample': '1 3 5 2 2',
        'expected': '2',
        'extension': 'Then try: Use zero-based indexing and define first match.',
    },
    {
        'id': 'PY-184',
        'topic': 'Arrays',
        'level': 'Medium',
        'title': 'Test and refine: Equilibrium index',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: total sum and rolling left sum',
        'sample': 'Start with 1 3 5 2 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use zero-based indexing and define first match.',
    },
    {
        'id': 'PY-185',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Implement: Bubble sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: basic adjacent passes',
        'sample': '5 1 4 2 8',
        'expected': '1 2 4 5 8',
        'extension': 'Then try: Stop early when a pass makes no swap.',
    },
    {
        'id': 'PY-186',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Test and refine: Bubble sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: basic adjacent passes',
        'sample': 'Start with 5 1 4 2 8; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Stop early when a pass makes no swap.',
    },
    {
        'id': 'PY-187',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Implement: Bubble sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: optimized shrinking boundary',
        'sample': '5 1 4 2 8',
        'expected': '1 2 4 5 8',
        'extension': 'Then try: Stop early when a pass makes no swap.',
    },
    {
        'id': 'PY-188',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Test and refine: Bubble sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: optimized shrinking boundary',
        'sample': 'Start with 5 1 4 2 8; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Stop early when a pass makes no swap.',
    },
    {
        'id': 'PY-189',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Implement: Insertion sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: shift larger items',
        'sample': '9 5 1 4 3',
        'expected': '1 3 4 5 9',
        'extension': 'Then try: Preserve stability.',
    },
    {
        'id': 'PY-190',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Test and refine: Insertion sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: shift larger items',
        'sample': 'Start with 9 5 1 4 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve stability.',
    },
    {
        'id': 'PY-191',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Implement: Insertion sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: binary-search insertion position',
        'sample': '9 5 1 4 3',
        'expected': '1 3 4 5 9',
        'extension': 'Then try: Preserve stability.',
    },
    {
        'id': 'PY-192',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Test and refine: Insertion sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: binary-search insertion position',
        'sample': 'Start with 9 5 1 4 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve stability.',
    },
    {
        'id': 'PY-193',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Implement: Selection sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: minimum selection',
        'sample': '64 25 12 22 11',
        'expected': '11 12 22 25 64',
        'extension': 'Then try: Count swaps and comparisons.',
    },
    {
        'id': 'PY-194',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Test and refine: Selection sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: minimum selection',
        'sample': 'Start with 64 25 12 22 11; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Count swaps and comparisons.',
    },
    {
        'id': 'PY-195',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Implement: Selection sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: maximum selection from the end',
        'sample': '64 25 12 22 11',
        'expected': '11 12 22 25 64',
        'extension': 'Then try: Count swaps and comparisons.',
    },
    {
        'id': 'PY-196',
        'topic': 'Sorting',
        'level': 'Easy',
        'title': 'Test and refine: Selection sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: maximum selection from the end',
        'sample': 'Start with 64 25 12 22 11; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Count swaps and comparisons.',
    },
    {
        'id': 'PY-197',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: Merge sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive split and merge',
        'sample': '38 27 43 3 9 82 10',
        'expected': '3 9 10 27 38 43 82',
        'extension': 'Then try: State auxiliary memory use.',
    },
    {
        'id': 'PY-198',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: Merge sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive split and merge',
        'sample': 'Start with 38 27 43 3 9 82 10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: State auxiliary memory use.',
    },
    {
        'id': 'PY-199',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: Merge sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: bottom-up width-doubling merge',
        'sample': '38 27 43 3 9 82 10',
        'expected': '3 9 10 27 38 43 82',
        'extension': 'Then try: State auxiliary memory use.',
    },
    {
        'id': 'PY-200',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: Merge sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: bottom-up width-doubling merge',
        'sample': 'Start with 38 27 43 3 9 82 10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: State auxiliary memory use.',
    },
    {
        'id': 'PY-201',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: Quick sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Lomuto partition',
        'sample': '10 7 8 9 1 5',
        'expected': '1 5 7 8 9 10',
        'extension': 'Then try: Discuss worst-case input.',
    },
    {
        'id': 'PY-202',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: Quick sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Lomuto partition',
        'sample': 'Start with 10 7 8 9 1 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Discuss worst-case input.',
    },
    {
        'id': 'PY-203',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: Quick sort',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Hoare partition',
        'sample': '10 7 8 9 1 5',
        'expected': '1 5 7 8 9 10',
        'extension': 'Then try: Discuss worst-case input.',
    },
    {
        'id': 'PY-204',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: Quick sort',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Hoare partition',
        'sample': 'Start with 10 7 8 9 1 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Discuss worst-case input.',
    },
    {
        'id': 'PY-205',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: Dutch flag',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: count each color',
        'sample': '2 0 2 1 1 0',
        'expected': '0 0 1 1 2 2',
        'extension': 'Then try: Reject values outside 0, 1, and 2.',
    },
    {
        'id': 'PY-206',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: Dutch flag',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: count each color',
        'sample': 'Start with 2 0 2 1 1 0; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject values outside 0, 1, and 2.',
    },
    {
        'id': 'PY-207',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: Dutch flag',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: three pointers in one pass',
        'sample': '2 0 2 1 1 0',
        'expected': '0 0 1 1 2 2',
        'extension': 'Then try: Reject values outside 0, 1, and 2.',
    },
    {
        'id': 'PY-208',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: Dutch flag',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: three pointers in one pass',
        'sample': 'Start with 2 0 2 1 1 0; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject values outside 0, 1, and 2.',
    },
    {
        'id': 'PY-209',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: K largest values',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort full vector',
        'sample': '3 2 1 5 6 4; k=2',
        'expected': '6 5',
        'extension': 'Then try: Specify output ordering.',
    },
    {
        'id': 'PY-210',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: K largest values',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort full vector',
        'sample': 'Start with 3 2 1 5 6 4; k=2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Specify output ordering.',
    },
    {
        'id': 'PY-211',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Implement: K largest values',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: size-k min heap',
        'sample': '3 2 1 5 6 4; k=2',
        'expected': '6 5',
        'extension': 'Then try: Specify output ordering.',
    },
    {
        'id': 'PY-212',
        'topic': 'Sorting',
        'level': 'Medium',
        'title': 'Test and refine: K largest values',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: size-k min heap',
        'sample': 'Start with 3 2 1 5 6 4; k=2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Specify output ordering.',
    },
    {
        'id': 'PY-213',
        'topic': 'Sorting',
        'level': 'Hard',
        'title': 'Implement: Merge k sorted lists',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: concatenate then sort',
        'sample': '[1,4],[2,5],[3,6]',
        'expected': '1 2 3 4 5 6',
        'extension': 'Then try: Handle empty lists.',
    },
    {
        'id': 'PY-214',
        'topic': 'Sorting',
        'level': 'Hard',
        'title': 'Test and refine: Merge k sorted lists',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: concatenate then sort',
        'sample': 'Start with [1,4],[2,5],[3,6]; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle empty lists.',
    },
    {
        'id': 'PY-215',
        'topic': 'Sorting',
        'level': 'Hard',
        'title': 'Implement: Merge k sorted lists',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: min heap of current heads',
        'sample': '[1,4],[2,5],[3,6]',
        'expected': '1 2 3 4 5 6',
        'extension': 'Then try: Handle empty lists.',
    },
    {
        'id': 'PY-216',
        'topic': 'Sorting',
        'level': 'Hard',
        'title': 'Test and refine: Merge k sorted lists',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: min heap of current heads',
        'sample': 'Start with [1,4],[2,5],[3,6]; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle empty lists.',
    },
    {
        'id': 'PY-217',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: Binary search',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive range',
        'sample': '1 3 5 7 9; 7',
        'expected': '3',
        'extension': 'Then try: Input is sorted; avoid midpoint overflow.',
    },
    {
        'id': 'PY-218',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: Binary search',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive range',
        'sample': 'Start with 1 3 5 7 9; 7; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Input is sorted; avoid midpoint overflow.',
    },
    {
        'id': 'PY-219',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: Binary search',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: iterative half-open interval',
        'sample': '1 3 5 7 9; 7',
        'expected': '3',
        'extension': 'Then try: Input is sorted; avoid midpoint overflow.',
    },
    {
        'id': 'PY-220',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: Binary search',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: iterative half-open interval',
        'sample': 'Start with 1 3 5 7 9; 7; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Input is sorted; avoid midpoint overflow.',
    },
    {
        'id': 'PY-221',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: First occurrence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: linear scan',
        'sample': '1 2 2 2 5; 2',
        'expected': '1',
        'extension': 'Then try: Return the earliest matching index.',
    },
    {
        'id': 'PY-222',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: First occurrence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: linear scan',
        'sample': 'Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return the earliest matching index.',
    },
    {
        'id': 'PY-223',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: First occurrence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: lower bound',
        'sample': '1 2 2 2 5; 2',
        'expected': '1',
        'extension': 'Then try: Return the earliest matching index.',
    },
    {
        'id': 'PY-224',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: First occurrence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: lower bound',
        'sample': 'Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return the earliest matching index.',
    },
    {
        'id': 'PY-225',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: Last occurrence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: linear scan from right',
        'sample': '1 2 2 2 5; 2',
        'expected': '3',
        'extension': 'Then try: Return empty if target is absent.',
    },
    {
        'id': 'PY-226',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: Last occurrence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: linear scan from right',
        'sample': 'Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty if target is absent.',
    },
    {
        'id': 'PY-227',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: Last occurrence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: upper bound minus one',
        'sample': '1 2 2 2 5; 2',
        'expected': '3',
        'extension': 'Then try: Return empty if target is absent.',
    },
    {
        'id': 'PY-228',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: Last occurrence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: upper bound minus one',
        'sample': 'Start with 1 2 2 2 5; 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty if target is absent.',
    },
    {
        'id': 'PY-229',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Implement: Search rotated array',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: find pivot then binary search',
        'sample': '4 5 6 7 0 1 2; 0',
        'expected': '4',
        'extension': 'Then try: Assume distinct values.',
    },
    {
        'id': 'PY-230',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Test and refine: Search rotated array',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: find pivot then binary search',
        'sample': 'Start with 4 5 6 7 0 1 2; 0; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Assume distinct values.',
    },
    {
        'id': 'PY-231',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Implement: Search rotated array',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: one-pass modified binary search',
        'sample': '4 5 6 7 0 1 2; 0',
        'expected': '4',
        'extension': 'Then try: Assume distinct values.',
    },
    {
        'id': 'PY-232',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Test and refine: Search rotated array',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: one-pass modified binary search',
        'sample': 'Start with 4 5 6 7 0 1 2; 0; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Assume distinct values.',
    },
    {
        'id': 'PY-233',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: Integer square root',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: increment until next square exceeds n',
        'sample': '27',
        'expected': '5',
        'extension': 'Then try: Do not overflow when squaring.',
    },
    {
        'id': 'PY-234',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: Integer square root',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: increment until next square exceeds n',
        'sample': 'Start with 27; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not overflow when squaring.',
    },
    {
        'id': 'PY-235',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Implement: Integer square root',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: binary search using division',
        'sample': '27',
        'expected': '5',
        'extension': 'Then try: Do not overflow when squaring.',
    },
    {
        'id': 'PY-236',
        'topic': 'Searching',
        'level': 'Easy',
        'title': 'Test and refine: Integer square root',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: binary search using division',
        'sample': 'Start with 27; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not overflow when squaring.',
    },
    {
        'id': 'PY-237',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Implement: Peak element',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: scan neighbors',
        'sample': '1 2 3 1',
        'expected': '2',
        'extension': 'Then try: Assume adjacent values differ.',
    },
    {
        'id': 'PY-238',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Test and refine: Peak element',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: scan neighbors',
        'sample': 'Start with 1 2 3 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Assume adjacent values differ.',
    },
    {
        'id': 'PY-239',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Implement: Peak element',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: binary slope search',
        'sample': '1 2 3 1',
        'expected': '2',
        'extension': 'Then try: Assume adjacent values differ.',
    },
    {
        'id': 'PY-240',
        'topic': 'Searching',
        'level': 'Medium',
        'title': 'Test and refine: Peak element',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: binary slope search',
        'sample': 'Start with 1 2 3 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Assume adjacent values differ.',
    },
    {
        'id': 'PY-241',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Implement: Power',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: linear recursive multiplication',
        'sample': '2 10',
        'expected': '1024',
        'extension': 'Then try: Compare O(n) and O(log n) methods.',
    },
    {
        'id': 'PY-242',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Test and refine: Power',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: linear recursive multiplication',
        'sample': 'Start with 2 10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Compare O(n) and O(log n) methods.',
    },
    {
        'id': 'PY-243',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Implement: Power',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: exponentiation by squaring',
        'sample': '2 10',
        'expected': '1024',
        'extension': 'Then try: Compare O(n) and O(log n) methods.',
    },
    {
        'id': 'PY-244',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Test and refine: Power',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: exponentiation by squaring',
        'sample': 'Start with 2 10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Compare O(n) and O(log n) methods.',
    },
    {
        'id': 'PY-245',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Generate subsets',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: include/exclude recursion',
        'sample': '1 2',
        'expected': '[],[1],[2],[1,2]',
        'extension': 'Then try: Include the empty subset.',
    },
    {
        'id': 'PY-246',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Generate subsets',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: include/exclude recursion',
        'sample': 'Start with 1 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Include the empty subset.',
    },
    {
        'id': 'PY-247',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Generate subsets',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: iterative doubling',
        'sample': '1 2',
        'expected': '[],[1],[2],[1,2]',
        'extension': 'Then try: Include the empty subset.',
    },
    {
        'id': 'PY-248',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Generate subsets',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: iterative doubling',
        'sample': 'Start with 1 2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Include the empty subset.',
    },
    {
        'id': 'PY-249',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Unique permutations',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort and next_permutation',
        'sample': 'aab',
        'expected': 'aab,aba,baa',
        'extension': 'Then try: Avoid duplicate outputs.',
    },
    {
        'id': 'PY-250',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Unique permutations',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort and next_permutation',
        'sample': 'Start with aab; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid duplicate outputs.',
    },
    {
        'id': 'PY-251',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Unique permutations',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: backtracking with per-depth set',
        'sample': 'aab',
        'expected': 'aab,aba,baa',
        'extension': 'Then try: Avoid duplicate outputs.',
    },
    {
        'id': 'PY-252',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Unique permutations',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: backtracking with per-depth set',
        'sample': 'Start with aab; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid duplicate outputs.',
    },
    {
        'id': 'PY-253',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Combinations',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: enumerate bit masks',
        'sample': 'n=4 k=2',
        'expected': '[1,2] ... [3,4]',
        'extension': 'Then try: Prune branches with too few remaining values.',
    },
    {
        'id': 'PY-254',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Combinations',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: enumerate bit masks',
        'sample': 'Start with n=4 k=2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Prune branches with too few remaining values.',
    },
    {
        'id': 'PY-255',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Combinations',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: backtracking by start index',
        'sample': 'n=4 k=2',
        'expected': '[1,2] ... [3,4]',
        'extension': 'Then try: Prune branches with too few remaining values.',
    },
    {
        'id': 'PY-256',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Combinations',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: backtracking by start index',
        'sample': 'Start with n=4 k=2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Prune branches with too few remaining values.',
    },
    {
        'id': 'PY-257',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Balanced parentheses',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: generate then validate',
        'sample': '3',
        'expected': '((())),(()()),(())(),...',
        'extension': 'Then try: Never allow a prefix with more closers than openers.',
    },
    {
        'id': 'PY-258',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Balanced parentheses',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: generate then validate',
        'sample': 'Start with 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Never allow a prefix with more closers than openers.',
    },
    {
        'id': 'PY-259',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Balanced parentheses',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: constrained backtracking',
        'sample': '3',
        'expected': '((())),(()()),(())(),...',
        'extension': 'Then try: Never allow a prefix with more closers than openers.',
    },
    {
        'id': 'PY-260',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Balanced parentheses',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: constrained backtracking',
        'sample': 'Start with 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Never allow a prefix with more closers than openers.',
    },
    {
        'id': 'PY-261',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Maze paths',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: enumerate paths with visited set',
        'sample': '2x2 open grid',
        'expected': 'DR,RD',
        'extension': 'Then try: Prevent revisiting cells.',
    },
    {
        'id': 'PY-262',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Maze paths',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: enumerate paths with visited set',
        'sample': 'Start with 2x2 open grid; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Prevent revisiting cells.',
    },
    {
        'id': 'PY-263',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Implement: Maze paths',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: backtracking with restore',
        'sample': '2x2 open grid',
        'expected': 'DR,RD',
        'extension': 'Then try: Prevent revisiting cells.',
    },
    {
        'id': 'PY-264',
        'topic': 'Recursion',
        'level': 'Medium',
        'title': 'Test and refine: Maze paths',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: backtracking with restore',
        'sample': 'Start with 2x2 open grid; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Prevent revisiting cells.',
    },
    {
        'id': 'PY-265',
        'topic': 'Recursion',
        'level': 'Hard',
        'title': 'Implement: N queens',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: check board cells',
        'sample': '4',
        'expected': '2 solutions',
        'extension': 'Then try: No two queens share row, column, or diagonal.',
    },
    {
        'id': 'PY-266',
        'topic': 'Recursion',
        'level': 'Hard',
        'title': 'Test and refine: N queens',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: check board cells',
        'sample': 'Start with 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: No two queens share row, column, or diagonal.',
    },
    {
        'id': 'PY-267',
        'topic': 'Recursion',
        'level': 'Hard',
        'title': 'Implement: N queens',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: column and diagonal occupancy sets',
        'sample': '4',
        'expected': '2 solutions',
        'extension': 'Then try: No two queens share row, column, or diagonal.',
    },
    {
        'id': 'PY-268',
        'topic': 'Recursion',
        'level': 'Hard',
        'title': 'Test and refine: N queens',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: column and diagonal occupancy sets',
        'sample': 'Start with 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: No two queens share row, column, or diagonal.',
    },
    {
        'id': 'PY-269',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Implement: Tower of Hanoi',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive decomposition',
        'sample': '3',
        'expected': '7 moves',
        'extension': 'Then try: Move only one disk and never put a larger disk on a smaller one.',
    },
    {
        'id': 'PY-270',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Test and refine: Tower of Hanoi',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive decomposition',
        'sample': 'Start with 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Move only one disk and never put a larger disk on a smaller one.',
    },
    {
        'id': 'PY-271',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Implement: Tower of Hanoi',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: explicit move-stack simulation',
        'sample': '3',
        'expected': '7 moves',
        'extension': 'Then try: Move only one disk and never put a larger disk on a smaller one.',
    },
    {
        'id': 'PY-272',
        'topic': 'Recursion',
        'level': 'Easy',
        'title': 'Test and refine: Tower of Hanoi',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: explicit move-stack simulation',
        'sample': 'Start with 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Move only one disk and never put a larger disk on a smaller one.',
    },
    {
        'id': 'PY-273',
        'topic': 'StackQueue',
        'level': 'Easy',
        'title': 'Implement: Balanced brackets',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stack expected closing tokens',
        'sample': '([]{})',
        'expected': 'true',
        'extension': 'Then try: Test premature closing and mixed types.',
    },
    {
        'id': 'PY-274',
        'topic': 'StackQueue',
        'level': 'Easy',
        'title': 'Test and refine: Balanced brackets',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stack expected closing tokens',
        'sample': 'Start with ([]{}); add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Test premature closing and mixed types.',
    },
    {
        'id': 'PY-275',
        'topic': 'StackQueue',
        'level': 'Easy',
        'title': 'Implement: Balanced brackets',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stack opening tokens with matching lookup',
        'sample': '([]{})',
        'expected': 'true',
        'extension': 'Then try: Test premature closing and mixed types.',
    },
    {
        'id': 'PY-276',
        'topic': 'StackQueue',
        'level': 'Easy',
        'title': 'Test and refine: Balanced brackets',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stack opening tokens with matching lookup',
        'sample': 'Start with ([]{}); add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Test premature closing and mixed types.',
    },
    {
        'id': 'PY-277',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Queue using stacks',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: transfer on every pop',
        'sample': 'push 1 2; pop',
        'expected': '1',
        'extension': 'Then try: Each element should move only amortized once.',
    },
    {
        'id': 'PY-278',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Queue using stacks',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: transfer on every pop',
        'sample': 'Start with push 1 2; pop; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Each element should move only amortized once.',
    },
    {
        'id': 'PY-279',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Queue using stacks',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: lazy transfer when output stack empties',
        'sample': 'push 1 2; pop',
        'expected': '1',
        'extension': 'Then try: Each element should move only amortized once.',
    },
    {
        'id': 'PY-280',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Queue using stacks',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: lazy transfer when output stack empties',
        'sample': 'Start with push 1 2; pop; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Each element should move only amortized once.',
    },
    {
        'id': 'PY-281',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Min stack',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: store pair(value,min-so-far)',
        'sample': 'push 5 2 8; min',
        'expected': '2',
        'extension': 'Then try: All operations should be O(1).',
    },
    {
        'id': 'PY-282',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Min stack',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: store pair(value,min-so-far)',
        'sample': 'Start with push 5 2 8; min; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: All operations should be O(1).',
    },
    {
        'id': 'PY-283',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Min stack',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: store only minimum changes',
        'sample': 'push 5 2 8; min',
        'expected': '2',
        'extension': 'Then try: All operations should be O(1).',
    },
    {
        'id': 'PY-284',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Min stack',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: store only minimum changes',
        'sample': 'Start with push 5 2 8; min; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: All operations should be O(1).',
    },
    {
        'id': 'PY-285',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Next greater element',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: scan right for each position',
        'sample': '4 5 2 25',
        'expected': '5 25 25 -1',
        'extension': 'Then try: Use -1 when no greater element exists.',
    },
    {
        'id': 'PY-286',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Next greater element',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: scan right for each position',
        'sample': 'Start with 4 5 2 25; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use -1 when no greater element exists.',
    },
    {
        'id': 'PY-287',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Next greater element',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: monotonic stack',
        'sample': '4 5 2 25',
        'expected': '5 25 25 -1',
        'extension': 'Then try: Use -1 when no greater element exists.',
    },
    {
        'id': 'PY-288',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Next greater element',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: monotonic stack',
        'sample': 'Start with 4 5 2 25; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use -1 when no greater element exists.',
    },
    {
        'id': 'PY-289',
        'topic': 'StackQueue',
        'level': 'Hard',
        'title': 'Implement: Sliding maximum',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: multiset window',
        'sample': '1 3 -1 -3 5 3 6 7; k=3',
        'expected': '3 3 5 5 6 7',
        'extension': 'Then try: Reject k=0 and handle k>n.',
    },
    {
        'id': 'PY-290',
        'topic': 'StackQueue',
        'level': 'Hard',
        'title': 'Test and refine: Sliding maximum',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: multiset window',
        'sample': 'Start with 1 3 -1 -3 5 3 6 7; k=3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject k=0 and handle k>n.',
    },
    {
        'id': 'PY-291',
        'topic': 'StackQueue',
        'level': 'Hard',
        'title': 'Implement: Sliding maximum',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: monotonic deque',
        'sample': '1 3 -1 -3 5 3 6 7; k=3',
        'expected': '3 3 5 5 6 7',
        'extension': 'Then try: Reject k=0 and handle k>n.',
    },
    {
        'id': 'PY-292',
        'topic': 'StackQueue',
        'level': 'Hard',
        'title': 'Test and refine: Sliding maximum',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: monotonic deque',
        'sample': 'Start with 1 3 -1 -3 5 3 6 7; k=3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject k=0 and handle k>n.',
    },
    {
        'id': 'PY-293',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Postfix evaluation',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: tokenize with operand stack',
        'sample': '2 3 4 * +',
        'expected': '14',
        'extension': 'Then try: Reject missing operands and division by zero.',
    },
    {
        'id': 'PY-294',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Postfix evaluation',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: tokenize with operand stack',
        'sample': 'Start with 2 3 4 * +; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject missing operands and division by zero.',
    },
    {
        'id': 'PY-295',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Implement: Postfix evaluation',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: parse tokens and apply operator table',
        'sample': '2 3 4 * +',
        'expected': '14',
        'extension': 'Then try: Reject missing operands and division by zero.',
    },
    {
        'id': 'PY-296',
        'topic': 'StackQueue',
        'level': 'Medium',
        'title': 'Test and refine: Postfix evaluation',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: parse tokens and apply operator table',
        'sample': 'Start with 2 3 4 * +; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject missing operands and division by zero.',
    },
    {
        'id': 'PY-297',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Reverse linked list',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: iterative pointer reversal',
        'sample': '1->2->3',
        'expected': '3->2->1',
        'extension': 'Then try: Preserve ownership and terminate final next pointer.',
    },
    {
        'id': 'PY-298',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Reverse linked list',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: iterative pointer reversal',
        'sample': 'Start with 1->2->3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve ownership and terminate final next pointer.',
    },
    {
        'id': 'PY-299',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Reverse linked list',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive head-tail return',
        'sample': '1->2->3',
        'expected': '3->2->1',
        'extension': 'Then try: Preserve ownership and terminate final next pointer.',
    },
    {
        'id': 'PY-300',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Reverse linked list',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive head-tail return',
        'sample': 'Start with 1->2->3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Preserve ownership and terminate final next pointer.',
    },
    {
        'id': 'PY-301',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Detect list cycle',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: visited address set',
        'sample': '1->2->3->2',
        'expected': 'true',
        'extension': 'Then try: Do not mutate list nodes.',
    },
    {
        'id': 'PY-302',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Detect list cycle',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: visited address set',
        'sample': 'Start with 1->2->3->2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not mutate list nodes.',
    },
    {
        'id': 'PY-303',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Detect list cycle',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Floyd slow-fast pointers',
        'sample': '1->2->3->2',
        'expected': 'true',
        'extension': 'Then try: Do not mutate list nodes.',
    },
    {
        'id': 'PY-304',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Detect list cycle',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Floyd slow-fast pointers',
        'sample': 'Start with 1->2->3->2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Do not mutate list nodes.',
    },
    {
        'id': 'PY-305',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Middle list node',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: count then advance halfway',
        'sample': '1->2->3->4->5',
        'expected': '3',
        'extension': 'Then try: Define which middle is returned for even length.',
    },
    {
        'id': 'PY-306',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Middle list node',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: count then advance halfway',
        'sample': 'Start with 1->2->3->4->5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define which middle is returned for even length.',
    },
    {
        'id': 'PY-307',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Middle list node',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: slow-fast pointers',
        'sample': '1->2->3->4->5',
        'expected': '3',
        'extension': 'Then try: Define which middle is returned for even length.',
    },
    {
        'id': 'PY-308',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Middle list node',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: slow-fast pointers',
        'sample': 'Start with 1->2->3->4->5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define which middle is returned for even length.',
    },
    {
        'id': 'PY-309',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: BST insertion and lookup',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive operations',
        'sample': 'insert 8,3,10; find 3',
        'expected': 'true',
        'extension': 'Then try: Specify duplicate-key behavior.',
    },
    {
        'id': 'PY-310',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: BST insertion and lookup',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive operations',
        'sample': 'Start with insert 8,3,10; find 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Specify duplicate-key behavior.',
    },
    {
        'id': 'PY-311',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: BST insertion and lookup',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: iterative operations',
        'sample': 'insert 8,3,10; find 3',
        'expected': 'true',
        'extension': 'Then try: Specify duplicate-key behavior.',
    },
    {
        'id': 'PY-312',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: BST insertion and lookup',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: iterative operations',
        'sample': 'Start with insert 8,3,10; find 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Specify duplicate-key behavior.',
    },
    {
        'id': 'PY-313',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: Validate BST',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: inorder monotonicity',
        'sample': 'root 5; left 1; right 7',
        'expected': 'true',
        'extension': 'Then try: Check full ancestor bounds, not only parent values.',
    },
    {
        'id': 'PY-314',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: Validate BST',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: inorder monotonicity',
        'sample': 'Start with root 5; left 1; right 7; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Check full ancestor bounds, not only parent values.',
    },
    {
        'id': 'PY-315',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: Validate BST',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: propagate lower and upper bounds',
        'sample': 'root 5; left 1; right 7',
        'expected': 'true',
        'extension': 'Then try: Check full ancestor bounds, not only parent values.',
    },
    {
        'id': 'PY-316',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: Validate BST',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: propagate lower and upper bounds',
        'sample': 'Start with root 5; left 1; right 7; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Check full ancestor bounds, not only parent values.',
    },
    {
        'id': 'PY-317',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Tree level order',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: queue by level width',
        'sample': '1 / 2 3 / 4 5',
        'expected': '[[1],[2,3],[4,5]]',
        'extension': 'Then try: Return empty for a null root.',
    },
    {
        'id': 'PY-318',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Tree level order',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: queue by level width',
        'sample': 'Start with 1 / 2 3 / 4 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty for a null root.',
    },
    {
        'id': 'PY-319',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Implement: Tree level order',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: queue with depth labels',
        'sample': '1 / 2 3 / 4 5',
        'expected': '[[1],[2,3],[4,5]]',
        'extension': 'Then try: Return empty for a null root.',
    },
    {
        'id': 'PY-320',
        'topic': 'ListsTrees',
        'level': 'Easy',
        'title': 'Test and refine: Tree level order',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: queue with depth labels',
        'sample': 'Start with 1 / 2 3 / 4 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty for a null root.',
    },
    {
        'id': 'PY-321',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: Lowest common ancestor',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: search paths for each target',
        'sample': 'BST nodes 2 and 8 under 5',
        'expected': '5',
        'extension': 'Then try: Handle missing nodes explicitly.',
    },
    {
        'id': 'PY-322',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: Lowest common ancestor',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: search paths for each target',
        'sample': 'Start with BST nodes 2 and 8 under 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle missing nodes explicitly.',
    },
    {
        'id': 'PY-323',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: Lowest common ancestor',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: single BST descent',
        'sample': 'BST nodes 2 and 8 under 5',
        'expected': '5',
        'extension': 'Then try: Handle missing nodes explicitly.',
    },
    {
        'id': 'PY-324',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: Lowest common ancestor',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: single BST descent',
        'sample': 'Start with BST nodes 2 and 8 under 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle missing nodes explicitly.',
    },
    {
        'id': 'PY-325',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: Tree diameter',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: height helper at every node',
        'sample': 'balanced 5-node tree',
        'expected': '3 edges',
        'extension': 'Then try: Return edge count.',
    },
    {
        'id': 'PY-326',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: Tree diameter',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: height helper at every node',
        'sample': 'Start with balanced 5-node tree; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return edge count.',
    },
    {
        'id': 'PY-327',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Implement: Tree diameter',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: one postorder traversal',
        'sample': 'balanced 5-node tree',
        'expected': '3 edges',
        'extension': 'Then try: Return edge count.',
    },
    {
        'id': 'PY-328',
        'topic': 'ListsTrees',
        'level': 'Medium',
        'title': 'Test and refine: Tree diameter',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: one postorder traversal',
        'sample': 'Start with balanced 5-node tree; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return edge count.',
    },
    {
        'id': 'PY-329',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Implement: Breadth-first traversal',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: queue and visited vector',
        'sample': '0:{1,2}; 1:{3}',
        'expected': '0 1 2 3',
        'extension': 'Then try: Mark visited when enqueuing.',
    },
    {
        'id': 'PY-330',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Test and refine: Breadth-first traversal',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: queue and visited vector',
        'sample': 'Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Mark visited when enqueuing.',
    },
    {
        'id': 'PY-331',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Implement: Breadth-first traversal',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: queue and distance array',
        'sample': '0:{1,2}; 1:{3}',
        'expected': '0 1 2 3',
        'extension': 'Then try: Mark visited when enqueuing.',
    },
    {
        'id': 'PY-332',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Test and refine: Breadth-first traversal',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: queue and distance array',
        'sample': 'Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Mark visited when enqueuing.',
    },
    {
        'id': 'PY-333',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Implement: Depth-first traversal',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive DFS',
        'sample': '0:{1,2}; 1:{3}',
        'expected': '0 1 3 2',
        'extension': 'Then try: Avoid revisiting vertices in cycles.',
    },
    {
        'id': 'PY-334',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Test and refine: Depth-first traversal',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive DFS',
        'sample': 'Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid revisiting vertices in cycles.',
    },
    {
        'id': 'PY-335',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Implement: Depth-first traversal',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: explicit stack',
        'sample': '0:{1,2}; 1:{3}',
        'expected': '0 1 3 2',
        'extension': 'Then try: Avoid revisiting vertices in cycles.',
    },
    {
        'id': 'PY-336',
        'topic': 'Graphs',
        'level': 'Easy',
        'title': 'Test and refine: Depth-first traversal',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: explicit stack',
        'sample': 'Start with 0:{1,2}; 1:{3}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Avoid revisiting vertices in cycles.',
    },
    {
        'id': 'PY-337',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Cycle in undirected graph',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: DFS parent tracking',
        'sample': 'triangle edges',
        'expected': 'true',
        'extension': 'Then try: Account for parent edge.',
    },
    {
        'id': 'PY-338',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Cycle in undirected graph',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: DFS parent tracking',
        'sample': 'Start with triangle edges; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Account for parent edge.',
    },
    {
        'id': 'PY-339',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Cycle in undirected graph',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: disjoint-set union',
        'sample': 'triangle edges',
        'expected': 'true',
        'extension': 'Then try: Account for parent edge.',
    },
    {
        'id': 'PY-340',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Cycle in undirected graph',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: disjoint-set union',
        'sample': 'Start with triangle edges; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Account for parent edge.',
    },
    {
        'id': 'PY-341',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Topological order',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: DFS color states',
        'sample': '0->2,1->2',
        'expected': '0 1 2',
        'extension': 'Then try: Report a cycle rather than partial order.',
    },
    {
        'id': 'PY-342',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Topological order',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: DFS color states',
        'sample': 'Start with 0->2,1->2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Report a cycle rather than partial order.',
    },
    {
        'id': 'PY-343',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Topological order',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Kahn indegree queue',
        'sample': '0->2,1->2',
        'expected': '0 1 2',
        'extension': 'Then try: Report a cycle rather than partial order.',
    },
    {
        'id': 'PY-344',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Topological order',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Kahn indegree queue',
        'sample': 'Start with 0->2,1->2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Report a cycle rather than partial order.',
    },
    {
        'id': 'PY-345',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Shortest unweighted path',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: BFS predecessor array',
        'sample': '0-1-3; 0-2-3',
        'expected': '0 1 3',
        'extension': 'Then try: Return empty when unreachable.',
    },
    {
        'id': 'PY-346',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Shortest unweighted path',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: BFS predecessor array',
        'sample': 'Start with 0-1-3; 0-2-3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty when unreachable.',
    },
    {
        'id': 'PY-347',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Shortest unweighted path',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: bidirectional BFS',
        'sample': '0-1-3; 0-2-3',
        'expected': '0 1 3',
        'extension': 'Then try: Return empty when unreachable.',
    },
    {
        'id': 'PY-348',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Shortest unweighted path',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: bidirectional BFS',
        'sample': 'Start with 0-1-3; 0-2-3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return empty when unreachable.',
    },
    {
        'id': 'PY-349',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Dijkstra shortest paths',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: O(V^2) scan',
        'sample': '0-1:4, 0-2:1, 2-1:2',
        'expected': '0 3 1',
        'extension': 'Then try: Reject negative edge weights.',
    },
    {
        'id': 'PY-350',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Dijkstra shortest paths',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: O(V^2) scan',
        'sample': 'Start with 0-1:4, 0-2:1, 2-1:2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject negative edge weights.',
    },
    {
        'id': 'PY-351',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Dijkstra shortest paths',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: priority queue with stale-entry check',
        'sample': '0-1:4, 0-2:1, 2-1:2',
        'expected': '0 3 1',
        'extension': 'Then try: Reject negative edge weights.',
    },
    {
        'id': 'PY-352',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Dijkstra shortest paths',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: priority queue with stale-entry check',
        'sample': 'Start with 0-1:4, 0-2:1, 2-1:2; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject negative edge weights.',
    },
    {
        'id': 'PY-353',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Minimum spanning tree',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Prim with adjacency matrix',
        'sample': 'edges 0-1:1,1-2:2,0-2:5',
        'expected': '3',
        'extension': 'Then try: Report disconnected graph.',
    },
    {
        'id': 'PY-354',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Minimum spanning tree',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Prim with adjacency matrix',
        'sample': 'Start with edges 0-1:1,1-2:2,0-2:5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Report disconnected graph.',
    },
    {
        'id': 'PY-355',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Implement: Minimum spanning tree',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Kruskal with disjoint set',
        'sample': 'edges 0-1:1,1-2:2,0-2:5',
        'expected': '3',
        'extension': 'Then try: Report disconnected graph.',
    },
    {
        'id': 'PY-356',
        'topic': 'Graphs',
        'level': 'Medium',
        'title': 'Test and refine: Minimum spanning tree',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Kruskal with disjoint set',
        'sample': 'Start with edges 0-1:1,1-2:2,0-2:5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Report disconnected graph.',
    },
    {
        'id': 'PY-357',
        'topic': 'DynamicProgramming',
        'level': 'Easy',
        'title': 'Implement: Climb stairs',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: memoized recursion',
        'sample': '5',
        'expected': '8',
        'extension': 'Then try: Take one or two steps.',
    },
    {
        'id': 'PY-358',
        'topic': 'DynamicProgramming',
        'level': 'Easy',
        'title': 'Test and refine: Climb stairs',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: memoized recursion',
        'sample': 'Start with 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Take one or two steps.',
    },
    {
        'id': 'PY-359',
        'topic': 'DynamicProgramming',
        'level': 'Easy',
        'title': 'Implement: Climb stairs',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: rolling tabulation',
        'sample': '5',
        'expected': '8',
        'extension': 'Then try: Take one or two steps.',
    },
    {
        'id': 'PY-360',
        'topic': 'DynamicProgramming',
        'level': 'Easy',
        'title': 'Test and refine: Climb stairs',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: rolling tabulation',
        'sample': 'Start with 5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Take one or two steps.',
    },
    {
        'id': 'PY-361',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Minimum coins',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: top-down memoization',
        'sample': '1 3 4; amount=6',
        'expected': '2',
        'extension': 'Then try: Return -1 when impossible.',
    },
    {
        'id': 'PY-362',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Minimum coins',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: top-down memoization',
        'sample': 'Start with 1 3 4; amount=6; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return -1 when impossible.',
    },
    {
        'id': 'PY-363',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Minimum coins',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: bottom-up tabulation',
        'sample': '1 3 4; amount=6',
        'expected': '2',
        'extension': 'Then try: Return -1 when impossible.',
    },
    {
        'id': 'PY-364',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Minimum coins',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: bottom-up tabulation',
        'sample': 'Start with 1 3 4; amount=6; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Return -1 when impossible.',
    },
    {
        'id': 'PY-365',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Coin combinations',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive choose-or-skip',
        'sample': '1 2 5; amount=5',
        'expected': '4',
        'extension': 'Then try: Order of coins must not create duplicate combinations.',
    },
    {
        'id': 'PY-366',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Coin combinations',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive choose-or-skip',
        'sample': 'Start with 1 2 5; amount=5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Order of coins must not create duplicate combinations.',
    },
    {
        'id': 'PY-367',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Coin combinations',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: one-dimensional table by coin',
        'sample': '1 2 5; amount=5',
        'expected': '4',
        'extension': 'Then try: Order of coins must not create duplicate combinations.',
    },
    {
        'id': 'PY-368',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Coin combinations',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: one-dimensional table by coin',
        'sample': 'Start with 1 2 5; amount=5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Order of coins must not create duplicate combinations.',
    },
    {
        'id': 'PY-369',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Longest common subsequence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive memo table',
        'sample': 'abcde ace',
        'expected': '3',
        'extension': 'Then try: Subsequence need not be contiguous.',
    },
    {
        'id': 'PY-370',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Longest common subsequence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive memo table',
        'sample': 'Start with abcde ace; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Subsequence need not be contiguous.',
    },
    {
        'id': 'PY-371',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Longest common subsequence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: rolling-row tabulation',
        'sample': 'abcde ace',
        'expected': '3',
        'extension': 'Then try: Subsequence need not be contiguous.',
    },
    {
        'id': 'PY-372',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Longest common subsequence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: rolling-row tabulation',
        'sample': 'Start with abcde ace; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Subsequence need not be contiguous.',
    },
    {
        'id': 'PY-373',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Edit distance',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: memoized recursion',
        'sample': 'horse ros',
        'expected': '3',
        'extension': 'Then try: Insertion, deletion, and replacement each cost one.',
    },
    {
        'id': 'PY-374',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Edit distance',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: memoized recursion',
        'sample': 'Start with horse ros; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Insertion, deletion, and replacement each cost one.',
    },
    {
        'id': 'PY-375',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Edit distance',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: tabulation with two rows',
        'sample': 'horse ros',
        'expected': '3',
        'extension': 'Then try: Insertion, deletion, and replacement each cost one.',
    },
    {
        'id': 'PY-376',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Edit distance',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: tabulation with two rows',
        'sample': 'Start with horse ros; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Insertion, deletion, and replacement each cost one.',
    },
    {
        'id': 'PY-377',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Longest increasing subsequence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: O(n^2) DP',
        'sample': '10 9 2 5 3 7 101 18',
        'expected': '4',
        'extension': 'Then try: Subsequence is not required to be contiguous.',
    },
    {
        'id': 'PY-378',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Longest increasing subsequence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: O(n^2) DP',
        'sample': 'Start with 10 9 2 5 3 7 101 18; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Subsequence is not required to be contiguous.',
    },
    {
        'id': 'PY-379',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Longest increasing subsequence',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: tails with lower_bound',
        'sample': '10 9 2 5 3 7 101 18',
        'expected': '4',
        'extension': 'Then try: Subsequence is not required to be contiguous.',
    },
    {
        'id': 'PY-380',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Longest increasing subsequence',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: tails with lower_bound',
        'sample': 'Start with 10 9 2 5 3 7 101 18; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Subsequence is not required to be contiguous.',
    },
    {
        'id': 'PY-381',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: 0/1 knapsack',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: 2D item-capacity table',
        'sample': 'weights 1,3,4; values 15,20,30; cap 4',
        'expected': '35',
        'extension': 'Then try: Each item can be selected at most once.',
    },
    {
        'id': 'PY-382',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: 0/1 knapsack',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: 2D item-capacity table',
        'sample': 'Start with weights 1,3,4; values 15,20,30; cap 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Each item can be selected at most once.',
    },
    {
        'id': 'PY-383',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: 0/1 knapsack',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: 1D descending-capacity state',
        'sample': 'weights 1,3,4; values 15,20,30; cap 4',
        'expected': '35',
        'extension': 'Then try: Each item can be selected at most once.',
    },
    {
        'id': 'PY-384',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: 0/1 knapsack',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: 1D descending-capacity state',
        'sample': 'Start with weights 1,3,4; values 15,20,30; cap 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Each item can be selected at most once.',
    },
    {
        'id': 'PY-385',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Grid minimum path',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: recursive memoization',
        'sample': '1 3 1 / 1 5 1 / 4 2 1',
        'expected': '7',
        'extension': 'Then try: Moves only right or down.',
    },
    {
        'id': 'PY-386',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Grid minimum path',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: recursive memoization',
        'sample': 'Start with 1 3 1 / 1 5 1 / 4 2 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Moves only right or down.',
    },
    {
        'id': 'PY-387',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Implement: Grid minimum path',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: single-row tabulation',
        'sample': '1 3 1 / 1 5 1 / 4 2 1',
        'expected': '7',
        'extension': 'Then try: Moves only right or down.',
    },
    {
        'id': 'PY-388',
        'topic': 'DynamicProgramming',
        'level': 'Medium',
        'title': 'Test and refine: Grid minimum path',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: single-row tabulation',
        'sample': 'Start with 1 3 1 / 1 5 1 / 4 2 1; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Moves only right or down.',
    },
    {
        'id': 'PY-389',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Library loans',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Book and Member classes',
        'sample': 'add book; borrow; return',
        'expected': 'state updates correctly',
        'extension': 'Then try: Reject borrowing unavailable books and returning unborrowed books.',
    },
    {
        'id': 'PY-390',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Library loans',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Book and Member classes',
        'sample': 'Start with add book; borrow; return; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject borrowing unavailable books and returning unborrowed books.',
    },
    {
        'id': 'PY-391',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Library loans',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: Library owns records and validates operations',
        'sample': 'add book; borrow; return',
        'expected': 'state updates correctly',
        'extension': 'Then try: Reject borrowing unavailable books and returning unborrowed books.',
    },
    {
        'id': 'PY-392',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Library loans',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: Library owns records and validates operations',
        'sample': 'Start with add book; borrow; return; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject borrowing unavailable books and returning unborrowed books.',
    },
    {
        'id': 'PY-393',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Shape polymorphism',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: virtual interface',
        'sample': 'circle radius 2; rectangle 2x3',
        'expected': 'area and perimeter',
        'extension': 'Then try: Store derived shapes through owning base pointers.',
    },
    {
        'id': 'PY-394',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Shape polymorphism',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: virtual interface',
        'sample': 'Start with circle radius 2; rectangle 2x3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Store derived shapes through owning base pointers.',
    },
    {
        'id': 'PY-395',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Shape polymorphism',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: std::variant of shape types',
        'sample': 'circle radius 2; rectangle 2x3',
        'expected': 'area and perimeter',
        'extension': 'Then try: Store derived shapes through owning base pointers.',
    },
    {
        'id': 'PY-396',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Shape polymorphism',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: std::variant of shape types',
        'sample': 'Start with circle radius 2; rectangle 2x3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Store derived shapes through owning base pointers.',
    },
    {
        'id': 'PY-397',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Bank account transfer',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: withdraw then deposit with rollback',
        'sample': 'balance 100 and 25; transfer 30',
        'expected': '70 and 55',
        'extension': 'Then try: Transfer must not lose money on failure.',
    },
    {
        'id': 'PY-398',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Bank account transfer',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: withdraw then deposit with rollback',
        'sample': 'Start with balance 100 and 25; transfer 30; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Transfer must not lose money on failure.',
    },
    {
        'id': 'PY-399',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Bank account transfer',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: validate both then commit',
        'sample': 'balance 100 and 25; transfer 30',
        'expected': '70 and 55',
        'extension': 'Then try: Transfer must not lose money on failure.',
    },
    {
        'id': 'PY-400',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Bank account transfer',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: validate both then commit',
        'sample': 'Start with balance 100 and 25; transfer 30; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Transfer must not lose money on failure.',
    },
    {
        'id': 'PY-401',
        'topic': 'OOP',
        'level': 'Easy',
        'title': 'Implement: Student gradebook',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: vector of Student records',
        'sample': 'add marks 80,90; average',
        'expected': '85',
        'extension': 'Then try: Validate mark bounds and empty class behavior.',
    },
    {
        'id': 'PY-402',
        'topic': 'OOP',
        'level': 'Easy',
        'title': 'Test and refine: Student gradebook',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: vector of Student records',
        'sample': 'Start with add marks 80,90; average; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate mark bounds and empty class behavior.',
    },
    {
        'id': 'PY-403',
        'topic': 'OOP',
        'level': 'Easy',
        'title': 'Implement: Student gradebook',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: map student id to record',
        'sample': 'add marks 80,90; average',
        'expected': '85',
        'extension': 'Then try: Validate mark bounds and empty class behavior.',
    },
    {
        'id': 'PY-404',
        'topic': 'OOP',
        'level': 'Easy',
        'title': 'Test and refine: Student gradebook',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: map student id to record',
        'sample': 'Start with add marks 80,90; average; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate mark bounds and empty class behavior.',
    },
    {
        'id': 'PY-405',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Shopping cart',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: vector of cart lines',
        'sample': 'add item x2 at 499 cents',
        'expected': '998 cents',
        'extension': 'Then try: Use integer cents and validate quantity.',
    },
    {
        'id': 'PY-406',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Shopping cart',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: vector of cart lines',
        'sample': 'Start with add item x2 at 499 cents; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use integer cents and validate quantity.',
    },
    {
        'id': 'PY-407',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Implement: Shopping cart',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: map SKU to aggregated quantity',
        'sample': 'add item x2 at 499 cents',
        'expected': '998 cents',
        'extension': 'Then try: Use integer cents and validate quantity.',
    },
    {
        'id': 'PY-408',
        'topic': 'OOP',
        'level': 'Medium',
        'title': 'Test and refine: Shopping cart',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: map SKU to aggregated quantity',
        'sample': 'Start with add item x2 at 499 cents; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Use integer cents and validate quantity.',
    },
    {
        'id': 'PY-409',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Implement: Generic clamp',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: if-else comparisons',
        'sample': 'value 12; bounds 0,10',
        'expected': '10',
        'extension': 'Then try: Require a valid ordered range.',
    },
    {
        'id': 'PY-410',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Test and refine: Generic clamp',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: if-else comparisons',
        'sample': 'Start with value 12; bounds 0,10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Require a valid ordered range.',
    },
    {
        'id': 'PY-411',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Implement: Generic clamp',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: std::min/std::max composition',
        'sample': 'value 12; bounds 0,10',
        'expected': '10',
        'extension': 'Then try: Require a valid ordered range.',
    },
    {
        'id': 'PY-412',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Test and refine: Generic clamp',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: std::min/std::max composition',
        'sample': 'Start with value 12; bounds 0,10; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Require a valid ordered range.',
    },
    {
        'id': 'PY-413',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Implement: RAII file owner',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: unique_ptr with custom deleter',
        'sample': 'open and read a file',
        'expected': 'resource closes once',
        'extension': 'Then try: Disable copying and support moving.',
    },
    {
        'id': 'PY-414',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Test and refine: RAII file owner',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: unique_ptr with custom deleter',
        'sample': 'Start with open and read a file; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Disable copying and support moving.',
    },
    {
        'id': 'PY-415',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Implement: RAII file owner',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: small move-only wrapper',
        'sample': 'open and read a file',
        'expected': 'resource closes once',
        'extension': 'Then try: Disable copying and support moving.',
    },
    {
        'id': 'PY-416',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Test and refine: RAII file owner',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: small move-only wrapper',
        'sample': 'Start with open and read a file; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Disable copying and support moving.',
    },
    {
        'id': 'PY-417',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Implement: Optional parsing',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stringstream with end check',
        'sample': '42x',
        'expected': 'empty',
        'extension': 'Then try: Reject trailing characters and overflow.',
    },
    {
        'id': 'PY-418',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Test and refine: Optional parsing',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stringstream with end check',
        'sample': 'Start with 42x; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject trailing characters and overflow.',
    },
    {
        'id': 'PY-419',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Implement: Optional parsing',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: from_chars',
        'sample': '42x',
        'expected': 'empty',
        'extension': 'Then try: Reject trailing characters and overflow.',
    },
    {
        'id': 'PY-420',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Test and refine: Optional parsing',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: from_chars',
        'sample': 'Start with 42x; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject trailing characters and overflow.',
    },
    {
        'id': 'PY-421',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Implement: Variant message',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: std::visit with overloaded lambdas',
        'sample': 'Text{"hello"}',
        'expected': 'hello',
        'extension': 'Then try: Handle every alternative at compile time.',
    },
    {
        'id': 'PY-422',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Test and refine: Variant message',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: std::visit with overloaded lambdas',
        'sample': 'Start with Text{"hello"}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle every alternative at compile time.',
    },
    {
        'id': 'PY-423',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Implement: Variant message',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: std::get_if dispatch',
        'sample': 'Text{"hello"}',
        'expected': 'hello',
        'extension': 'Then try: Handle every alternative at compile time.',
    },
    {
        'id': 'PY-424',
        'topic': 'ModernCpp',
        'level': 'Medium',
        'title': 'Test and refine: Variant message',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: std::get_if dispatch',
        'sample': 'Start with Text{"hello"}; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle every alternative at compile time.',
    },
    {
        'id': 'PY-425',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Implement: Transform pipeline',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: copy_if then transform',
        'sample': '1 2 3 4',
        'expected': '4 9 16',
        'extension': 'Then try: Keep even inputs and square them.',
    },
    {
        'id': 'PY-426',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Test and refine: Transform pipeline',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: copy_if then transform',
        'sample': 'Start with 1 2 3 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Keep even inputs and square them.',
    },
    {
        'id': 'PY-427',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Implement: Transform pipeline',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: single loop with back_inserter',
        'sample': '1 2 3 4',
        'expected': '4 9 16',
        'extension': 'Then try: Keep even inputs and square them.',
    },
    {
        'id': 'PY-428',
        'topic': 'ModernCpp',
        'level': 'Easy',
        'title': 'Test and refine: Transform pipeline',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: single loop with back_inserter',
        'sample': 'Start with 1 2 3 4; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Keep even inputs and square them.',
    },
    {
        'id': 'PY-429',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Invoice total',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: validate then sum',
        'sample': '2 items at 350 cents',
        'expected': '700',
        'extension': 'Then try: Reject negative price and guard overflow.',
    },
    {
        'id': 'PY-430',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Invoice total',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: validate then sum',
        'sample': 'Start with 2 items at 350 cents; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject negative price and guard overflow.',
    },
    {
        'id': 'PY-431',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Invoice total',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: checked multiply-accumulate',
        'sample': '2 items at 350 cents',
        'expected': '700',
        'extension': 'Then try: Reject negative price and guard overflow.',
    },
    {
        'id': 'PY-432',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Invoice total',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: checked multiply-accumulate',
        'sample': 'Start with 2 items at 350 cents; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject negative price and guard overflow.',
    },
    {
        'id': 'PY-433',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Inventory restock',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: find then update',
        'sample': 'sku A, quantity 4, add 3',
        'expected': 'quantity 7',
        'extension': 'Then try: Reject unknown SKU and unsigned overflow.',
    },
    {
        'id': 'PY-434',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Inventory restock',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: find then update',
        'sample': 'Start with sku A, quantity 4, add 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject unknown SKU and unsigned overflow.',
    },
    {
        'id': 'PY-435',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Inventory restock',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: map insert_or_assign policy',
        'sample': 'sku A, quantity 4, add 3',
        'expected': 'quantity 7',
        'extension': 'Then try: Reject unknown SKU and unsigned overflow.',
    },
    {
        'id': 'PY-436',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Inventory restock',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: map insert_or_assign policy',
        'sample': 'Start with sku A, quantity 4, add 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject unknown SKU and unsigned overflow.',
    },
    {
        'id': 'PY-437',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Meeting conflict',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: compare every pair',
        'sample': '9-10, 10-11',
        'expected': 'true',
        'extension': 'Then try: Back-to-back meetings are allowed.',
    },
    {
        'id': 'PY-438',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Meeting conflict',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: compare every pair',
        'sample': 'Start with 9-10, 10-11; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Back-to-back meetings are allowed.',
    },
    {
        'id': 'PY-439',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Meeting conflict',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort by start then scan',
        'sample': '9-10, 10-11',
        'expected': 'true',
        'extension': 'Then try: Back-to-back meetings are allowed.',
    },
    {
        'id': 'PY-440',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Meeting conflict',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort by start then scan',
        'sample': 'Start with 9-10, 10-11; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Back-to-back meetings are allowed.',
    },
    {
        'id': 'PY-441',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Select meetings',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: try subsets for small n',
        'sample': '1-3,2-4,3-5',
        'expected': '1-3 and 3-5',
        'extension': 'Then try: Maximize count of non-overlapping intervals.',
    },
    {
        'id': 'PY-442',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Select meetings',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: try subsets for small n',
        'sample': 'Start with 1-3,2-4,3-5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Maximize count of non-overlapping intervals.',
    },
    {
        'id': 'PY-443',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Select meetings',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: earliest finishing greedy',
        'sample': '1-3,2-4,3-5',
        'expected': '1-3 and 3-5',
        'extension': 'Then try: Maximize count of non-overlapping intervals.',
    },
    {
        'id': 'PY-444',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Select meetings',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: earliest finishing greedy',
        'sample': 'Start with 1-3,2-4,3-5; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Maximize count of non-overlapping intervals.',
    },
    {
        'id': 'PY-445',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: CSV field escaping',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: scan and build result',
        'sample': 'two, items',
        'expected': '"two, items"',
        'extension': 'Then try: Double embedded quotes and quote fields containing comma, quote, or newline.',
    },
    {
        'id': 'PY-446',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: CSV field escaping',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: scan and build result',
        'sample': 'Start with two, items; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Double embedded quotes and quote fields containing comma, quote, or newline.',
    },
    {
        'id': 'PY-447',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: CSV field escaping',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: detect quote need then append escaped characters',
        'sample': 'two, items',
        'expected': '"two, items"',
        'extension': 'Then try: Double embedded quotes and quote fields containing comma, quote, or newline.',
    },
    {
        'id': 'PY-448',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: CSV field escaping',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: detect quote need then append escaped characters',
        'sample': 'Start with two, items; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Double embedded quotes and quote fields containing comma, quote, or newline.',
    },
    {
        'id': 'PY-449',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Word frequency report',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: tokenize then count',
        'sample': 'Hi hi!',
        'expected': 'hi:2',
        'extension': 'Then try: Ignore case and punctuation.',
    },
    {
        'id': 'PY-450',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Word frequency report',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: tokenize then count',
        'sample': 'Start with Hi hi!; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Ignore case and punctuation.',
    },
    {
        'id': 'PY-451',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Word frequency report',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: single-pass character state',
        'sample': 'Hi hi!',
        'expected': 'hi:2',
        'extension': 'Then try: Ignore case and punctuation.',
    },
    {
        'id': 'PY-452',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Word frequency report',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: single-pass character state',
        'sample': 'Start with Hi hi!; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Ignore case and punctuation.',
    },
    {
        'id': 'PY-453',
        'topic': 'Applied',
        'level': 'Hard',
        'title': 'Implement: Rate limiter',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: queue every request',
        'sample': 'limit 3 per 10 seconds',
        'expected': 'accept/reject',
        'extension': 'Then try: Old timestamps expire at the window boundary.',
    },
    {
        'id': 'PY-454',
        'topic': 'Applied',
        'level': 'Hard',
        'title': 'Test and refine: Rate limiter',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: queue every request',
        'sample': 'Start with limit 3 per 10 seconds; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Old timestamps expire at the window boundary.',
    },
    {
        'id': 'PY-455',
        'topic': 'Applied',
        'level': 'Hard',
        'title': 'Implement: Rate limiter',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: prune timestamp deque',
        'sample': 'limit 3 per 10 seconds',
        'expected': 'accept/reject',
        'extension': 'Then try: Old timestamps expire at the window boundary.',
    },
    {
        'id': 'PY-456',
        'topic': 'Applied',
        'level': 'Hard',
        'title': 'Test and refine: Rate limiter',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: prune timestamp deque',
        'sample': 'Start with limit 3 per 10 seconds; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Old timestamps expire at the window boundary.',
    },
    {
        'id': 'PY-457',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Temperature summaries',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort then inspect',
        'sample': '18,20,22',
        'expected': 'min 18 max 22 mean 20',
        'extension': 'Then try: Reject empty data and non-finite readings.',
    },
    {
        'id': 'PY-458',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Temperature summaries',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort then inspect',
        'sample': 'Start with 18,20,22; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject empty data and non-finite readings.',
    },
    {
        'id': 'PY-459',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Temperature summaries',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: one-pass min/max/sum',
        'sample': '18,20,22',
        'expected': 'min 18 max 22 mean 20',
        'extension': 'Then try: Reject empty data and non-finite readings.',
    },
    {
        'id': 'PY-460',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Temperature summaries',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: one-pass min/max/sum',
        'sample': 'Start with 18,20,22; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject empty data and non-finite readings.',
    },
    {
        'id': 'PY-461',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Bank transaction ledger',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: replay into scalar',
        'sample': 'deposit 100; withdraw 25',
        'expected': '75',
        'extension': 'Then try: Reject overdraft and preserve transaction order.',
    },
    {
        'id': 'PY-462',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Bank transaction ledger',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: replay into scalar',
        'sample': 'Start with deposit 100; withdraw 25; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject overdraft and preserve transaction order.',
    },
    {
        'id': 'PY-463',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Bank transaction ledger',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: validate into staged balance then commit',
        'sample': 'deposit 100; withdraw 25',
        'expected': '75',
        'extension': 'Then try: Reject overdraft and preserve transaction order.',
    },
    {
        'id': 'PY-464',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Bank transaction ledger',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: validate into staged balance then commit',
        'sample': 'Start with deposit 100; withdraw 25; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject overdraft and preserve transaction order.',
    },
    {
        'id': 'PY-465',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: URL query parser',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: split string into pairs',
        'sample': '/p?a=1&b=two',
        'expected': 'a:1 b:two',
        'extension': 'Then try: Handle missing values and percent escapes.',
    },
    {
        'id': 'PY-466',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: URL query parser',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: split string into pairs',
        'sample': 'Start with /p?a=1&b=two; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle missing values and percent escapes.',
    },
    {
        'id': 'PY-467',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: URL query parser',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: single-pass delimiter state',
        'sample': '/p?a=1&b=two',
        'expected': 'a:1 b:two',
        'extension': 'Then try: Handle missing values and percent escapes.',
    },
    {
        'id': 'PY-468',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: URL query parser',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: single-pass delimiter state',
        'sample': 'Start with /p?a=1&b=two; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle missing values and percent escapes.',
    },
    {
        'id': 'PY-469',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Seat reservation',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: 2D boolean array',
        'sample': 'reserve row 2 seat 3',
        'expected': 'success',
        'extension': 'Then try: Reject out-of-range and already reserved seats.',
    },
    {
        'id': 'PY-470',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Seat reservation',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: 2D boolean array',
        'sample': 'Start with reserve row 2 seat 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject out-of-range and already reserved seats.',
    },
    {
        'id': 'PY-471',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Seat reservation',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: set of encoded seat keys',
        'sample': 'reserve row 2 seat 3',
        'expected': 'success',
        'extension': 'Then try: Reject out-of-range and already reserved seats.',
    },
    {
        'id': 'PY-472',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Seat reservation',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: set of encoded seat keys',
        'sample': 'Start with reserve row 2 seat 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject out-of-range and already reserved seats.',
    },
    {
        'id': 'PY-473',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Parking fee',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: simulate billing intervals',
        'sample': '08:30 to 10:00',
        'expected': 'fee by policy',
        'extension': 'Then try: Validate times and round partial billing units as specified.',
    },
    {
        'id': 'PY-474',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Parking fee',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: simulate billing intervals',
        'sample': 'Start with 08:30 to 10:00; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate times and round partial billing units as specified.',
    },
    {
        'id': 'PY-475',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Parking fee',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: duration arithmetic and ceiling division',
        'sample': '08:30 to 10:00',
        'expected': 'fee by policy',
        'extension': 'Then try: Validate times and round partial billing units as specified.',
    },
    {
        'id': 'PY-476',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Parking fee',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: duration arithmetic and ceiling division',
        'sample': 'Start with 08:30 to 10:00; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Validate times and round partial billing units as specified.',
    },
    {
        'id': 'PY-477',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Payroll summary',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: calculate employee-by-employee',
        'sample': 'hourly rate 20, hours 42',
        'expected': 'gross with overtime',
        'extension': 'Then try: Apply overtime after 40 hours and guard invalid entries.',
    },
    {
        'id': 'PY-478',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Payroll summary',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: calculate employee-by-employee',
        'sample': 'Start with hourly rate 20, hours 42; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Apply overtime after 40 hours and guard invalid entries.',
    },
    {
        'id': 'PY-479',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Payroll summary',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: separate pure pay calculation from report aggregation',
        'sample': 'hourly rate 20, hours 42',
        'expected': 'gross with overtime',
        'extension': 'Then try: Apply overtime after 40 hours and guard invalid entries.',
    },
    {
        'id': 'PY-480',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Payroll summary',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: separate pure pay calculation from report aggregation',
        'sample': 'Start with hourly rate 20, hours 42; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Apply overtime after 40 hours and guard invalid entries.',
    },
    {
        'id': 'PY-481',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Command parser',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: stringstream tokenization',
        'sample': 'MOVE 4 7',
        'expected': 'Move{4,7}',
        'extension': 'Then try: Reject missing, extra, or malformed arguments.',
    },
    {
        'id': 'PY-482',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Command parser',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: stringstream tokenization',
        'sample': 'Start with MOVE 4 7; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject missing, extra, or malformed arguments.',
    },
    {
        'id': 'PY-483',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Command parser',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: tokenize then validate with from_chars',
        'sample': 'MOVE 4 7',
        'expected': 'Move{4,7}',
        'extension': 'Then try: Reject missing, extra, or malformed arguments.',
    },
    {
        'id': 'PY-484',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Command parser',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: tokenize then validate with from_chars',
        'sample': 'Start with MOVE 4 7; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Reject missing, extra, or malformed arguments.',
    },
    {
        'id': 'PY-485',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Task priority queue',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: sort vector on pop',
        'sample': 'add priorities 2,5; pop',
        'expected': 'priority 5 first',
        'extension': 'Then try: Define stable ordering for equal priorities.',
    },
    {
        'id': 'PY-486',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Task priority queue',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: sort vector on pop',
        'sample': 'Start with add priorities 2,5; pop; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define stable ordering for equal priorities.',
    },
    {
        'id': 'PY-487',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Task priority queue',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: heap plus insertion sequence',
        'sample': 'add priorities 2,5; pop',
        'expected': 'priority 5 first',
        'extension': 'Then try: Define stable ordering for equal priorities.',
    },
    {
        'id': 'PY-488',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Task priority queue',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: heap plus insertion sequence',
        'sample': 'Start with add priorities 2,5; pop; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define stable ordering for equal priorities.',
    },
    {
        'id': 'PY-489',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Retry backoff',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: repeated doubling',
        'sample': '5, 100, 500',
        'expected': '100 200 400 500 500',
        'extension': 'Then try: Cap exponential growth without overflow.',
    },
    {
        'id': 'PY-490',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Retry backoff',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: repeated doubling',
        'sample': 'Start with 5, 100, 500; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Cap exponential growth without overflow.',
    },
    {
        'id': 'PY-491',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Implement: Retry backoff',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: checked shift or capped recurrence',
        'sample': '5, 100, 500',
        'expected': '100 200 400 500 500',
        'extension': 'Then try: Cap exponential growth without overflow.',
    },
    {
        'id': 'PY-492',
        'topic': 'Applied',
        'level': 'Medium',
        'title': 'Test and refine: Retry backoff',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: checked shift or capped recurrence',
        'sample': 'Start with 5, 100, 500; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Cap exponential growth without overflow.',
    },
    {
        'id': 'PY-493',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: File extension count',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: find last dot in each basename',
        'sample': 'a.cpp b.cpp c.txt',
        'expected': 'cpp:2 txt:1',
        'extension': 'Then try: Handle hidden files and paths without extension by policy.',
    },
    {
        'id': 'PY-494',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: File extension count',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: find last dot in each basename',
        'sample': 'Start with a.cpp b.cpp c.txt; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle hidden files and paths without extension by policy.',
    },
    {
        'id': 'PY-495',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: File extension count',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: filesystem path extension',
        'sample': 'a.cpp b.cpp c.txt',
        'expected': 'cpp:2 txt:1',
        'extension': 'Then try: Handle hidden files and paths without extension by policy.',
    },
    {
        'id': 'PY-496',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: File extension count',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: filesystem path extension',
        'sample': 'Start with a.cpp b.cpp c.txt; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Handle hidden files and paths without extension by policy.',
    },
    {
        'id': 'PY-497',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Pagination',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: copy selected indices',
        'sample': 'page 1 size 3',
        'expected': 'rows 3..5',
        'extension': 'Then try: Define zero-based pages and handle empty/out-of-range pages.',
    },
    {
        'id': 'PY-498',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Pagination',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: copy selected indices',
        'sample': 'Start with page 1 size 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define zero-based pages and handle empty/out-of-range pages.',
    },
    {
        'id': 'PY-499',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Implement: Pagination',
        'task': 'Implement the stated behavior and document edge cases. Write a complete solution in the target language.',
        'approach': 'Suggested approach: iterator range with clamped bounds',
        'sample': 'page 1 size 3',
        'expected': 'rows 3..5',
        'extension': 'Then try: Define zero-based pages and handle empty/out-of-range pages.',
    },
    {
        'id': 'PY-500',
        'topic': 'Applied',
        'level': 'Easy',
        'title': 'Test and refine: Pagination',
        'task': 'Create a small test table, then make the implementation handle boundary cases.',
        'approach': 'Compare a direct solution with: iterator range with clamped bounds',
        'sample': 'Start with page 1 size 3; add empty, singleton, and boundary inputs.',
        'expected': 'Correct sample result plus documented behavior for each edge case.',
        'extension': 'Further challenge: Define zero-based pages and handle empty/out-of-range pages.',
    },
)

def print_question(question: dict[str, str]) -> None:
    print(f"{question['id']} [{question['topic']}, {question['level']}] {question['title']}")
    print('  Task:', question['task'])
    print('  Approach:', question['approach'])
    print('  Sample:', question['sample'])
    print('  Expected:', question['expected'])
    print('  Extension:', question['extension'])

def print_questions(questions: Iterable[dict[str, str]]) -> None:
    selected = list(questions)
    print(f'Practice questions: {len(selected)}')
    for question in selected:
        print_question(question)

def print_all_questions() -> None:
    print_questions(PRACTICE_QUESTIONS)

def questions_for_topic(topic: str) -> list[dict[str, str]]:
    return [question for question in PRACTICE_QUESTIONS if question['topic'] == topic]

def find_question(question_id: str) -> Optional[dict[str, str]]:
    return next((question for question in PRACTICE_QUESTIONS if question['id'] == question_id), None)


def main(arguments: Optional[Sequence[str]] = None) -> int:
    import sys
    args = list(sys.argv[1:] if arguments is None else arguments)
    topics: dict[str, Callable[[], None]] = {
        "basics": demo_basics,
        "math": demo_math,
        "sequences": demo_sequences,
        "strings": demo_strings,
        "algorithms": demo_algorithms,
        "oop": demo_oop,
    }
    if not args or args[0] == "--list":
        print("topics:", " ".join(topics))
        print("practice: --questions [topic] | --question PY-P001")
        return 0
    if args[0] == "--questions":
        if len(args) > 1:
            selected = questions_for_topic(args[1])
            if not selected:
                print("No questions found for topic:", args[1])
                return 2
            print_questions(selected)
        else:
            print_all_questions()
        return 0
    if args[0] == "--question" and len(args) > 1:
        question = find_question(args[1])
        if question is None:
            print("Unknown question id:", args[1])
            return 2
        print_question(question)
        return 0
    demo = topics.get(args[0])
    if demo is None:
        print("Unknown topic:", args[0])
        return 2
    demo()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
