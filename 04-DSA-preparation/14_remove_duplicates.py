# Problem: Remove duplicates while preserving order.

def remove_duplicates(nums):
    result = []
    seen = set()

    for num in nums:
        if num not in seen:
            result.append(num)
            seen.add(num)

    return result

if __name__ == "__main__":
    print(remove_duplicates([1, 2, 2, 3, 1, 4]))

# Time Complexity: O(n) average
# Space Complexity: O(n)
