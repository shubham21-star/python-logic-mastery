# Problem: Find the second-largest distinct element.

def second_largest(nums):
    first = second = None

    for num in nums:
        if first is None or num > first:
            if num != first:
                second = first
                first = num
        elif num != first and (second is None or num > second):
            second = num

    return second

if __name__ == "__main__":
    print(second_largest([10, 5, 8, 20, 20]))  # 10
    print(second_largest([5, 5]))  # None

# Time Complexity: O(n)
# Space Complexity: O(1)
