# Problem: Find indices of two numbers whose sum equals target.

def two_sum(nums, target):
    seen = {}

    for index, value in enumerate(nums):
        complement = target - value

        if complement in seen:
            return [seen[complement], index]

        seen[value] = index

    return []

if __name__ == "__main__":
    print(two_sum([2, 7, 11, 15], 9))  # [0, 1]

# Time Complexity: O(n) average
# Space Complexity: O(n)
