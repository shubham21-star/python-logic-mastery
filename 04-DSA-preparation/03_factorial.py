# Problem: Find factorial of a number.

def factorial(n):
    if n < 0:
        raise ValueError("Negative numbers are not allowed")
    result = 1
    for i in range(2, n + 1):
        result *= i
    return result

if __name__ == "__main__":
    print(factorial(5))  # 120

# Time Complexity: O(n)
# Space Complexity: O(1)
