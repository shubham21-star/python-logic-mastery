# Problem: Find GCD using Euclidean Algorithm.

def gcd(a, b):
    while b:
        a, b = b, a % b
    return abs(a)

if __name__ == "__main__":
    print(gcd(12, 18))  # 6

# Time Complexity: O(log(min(a,b)))
# Space Complexity: O(1)
