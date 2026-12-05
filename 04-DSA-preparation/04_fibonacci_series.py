# Problem: Generate the first n Fibonacci numbers.

def fibonacci(n):
    if n < 0:
        raise ValueError("n must be non-negative")
    result = []
    a, b = 0, 1
    for _ in range(n):
        result.append(a)
        a, b = b, a + b
    return result

if __name__ == "__main__":
    print(fibonacci(7))  # [0, 1, 1, 2, 3, 5, 8]

# Time Complexity: O(n)
# Space Complexity: O(n)
