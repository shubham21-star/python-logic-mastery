# Problem: Find maximum contiguous subarray sum.
# Algorithm: Kadane's Algorithm.

def max_subarray_sum(nums):
    if not nums:
        raise ValueError("Array must not be empty")

    current = best = nums[0]

    for num in nums[1:]:
        current = max(num, current + num)
        best = max(best, current)

    return best

if __name__ == "__main__":
    nums = [-2, 1, -3, 4, -1, 2, 1, -5, 4]
    print(max_subarray_sum(nums))  # 6

# Time Complexity: O(n)
# Space Complexity: O(1)
