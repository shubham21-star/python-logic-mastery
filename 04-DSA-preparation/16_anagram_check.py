# Problem: Check whether two strings are anagrams.

def are_anagrams(first, second):
    first = first.replace(" ", "").lower()
    second = second.replace(" ", "").lower()

    return sorted(first) == sorted(second)

if __name__ == "__main__":
    print(are_anagrams("listen", "silent"))  # True
    print(are_anagrams("hello", "world"))    # False

# Time Complexity: O(n log n)
# Space Complexity: O(n)
