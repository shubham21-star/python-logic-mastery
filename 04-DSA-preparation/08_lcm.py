# Problem: Find LCM of two numbers.

def lcm(a, b):
    if a == 0 or b == 0:
        return 0

    x, y = abs(a), abs(b)
    while y:
        x, y = y, x % y

    return abs(a * b) // x

if __name__ == "__main__":
    print(lcm(12, 18))  # 36

# Time Complexity: O(log(min(a,b)))
# Space Complexity: O(1)
