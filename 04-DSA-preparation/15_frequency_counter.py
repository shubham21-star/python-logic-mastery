# Problem: Count the frequency of every element.

def frequency_counter(nums):
    frequency = {}

    for num in nums:
        frequency[num] = frequency.get(num, 0) + 1

    return frequency

if __name__ == "__main__":
    print(frequency_counter([1, 2, 2, 3, 1, 1]))

# Time Complexity: O(n) average
# Space Complexity: O(n)
