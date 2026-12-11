# Problem: Search for an element in a sorted array.

def binary_search(nums, target):
    left, right = 0, len(nums) - 1

    while left <= right:
        mid = left + (right - left) // 2

        if nums[mid] == target:
            return mid
        elif nums[mid] < target:
            left = mid + 1
        else:
            right = mid - 1

    return -1

if __name__ == "__main__":
    print(binary_search([1, 3, 5, 7, 9], 7))  # 3

# Time Complexity: O(log n)
# Space Complexity: O(1)
