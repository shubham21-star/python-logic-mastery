# Problem: Check whether a number is an Armstrong number.

def is_armstrong(n):
    if n < 0:
        return False

    digits = str(n)
    power = len(digits)
    total = sum(int(digit) ** power for digit in digits)

    return total == n

if __name__ == "__main__":
    print(is_armstrong(153))  # True
    print(is_armstrong(123))  # False

# Time Complexity: O(d)
# Space Complexity: O(d)
