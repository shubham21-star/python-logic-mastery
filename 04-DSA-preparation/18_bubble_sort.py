# Problem: Sort an array using Bubble Sort.

def bubble_sort(nums):
    arr = nums.copy()
    n = len(arr)

    for i in range(n):
        swapped = False

        for j in range(n - i - 1):
            if arr[j] > arr[j + 1]:
                arr[j], arr[j + 1] = arr[j + 1], arr[j]
                swapped = True

        if not swapped:
            break

    return arr

if __name__ == "__main__":
    print(bubble_sort([5, 2, 8, 1, 3]))

# Time Complexity: O(n^2) worst case
# Space Complexity: O(n) including copy
