# Problem: Calculate the sum of digits of a number.

def sum_of_digits(n):
    total = 0
    n = abs(n)

    while n > 0:
        total += n % 10
        n //= 10

    return total

if __name__ == "__main__":
    print(sum_of_digits(1234))  # 10

# Time Complexity: O(d)
# Space Complexity: O(1)
