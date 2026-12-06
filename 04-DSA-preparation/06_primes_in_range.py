# Problem: Find all prime numbers in a given range.

def primes_in_range(start, end):
    primes = []
    for number in range(max(2, start), end + 1):
        prime = True
        for i in range(2, int(number ** 0.5) + 1):
            if number % i == 0:
                prime = False
                break
        if prime:
            primes.append(number)
    return primes

if __name__ == "__main__":
    print(primes_in_range(1, 30))

# Time Complexity: O(k * sqrt(end)), where k is range size
# Space Complexity: O(p), where p is number of primes found
