# Problem: Find the missing number from 0 to n.

def missing_number(nums):
    n = len(nums)
    expected_sum = n * (n + 1) // 2
    return expected_sum - sum(nums)

if __name__ == "__main__":
    print(missing_number([3, 0, 1]))  # 2

# Time Complexity: O(n)
# Space Complexity: O(1)
