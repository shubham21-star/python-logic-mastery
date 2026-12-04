# Problem: Reverse a string without using slicing.

def reverse_string(text):
    result = ""
    for char in text:
        result = char + result
    return result

if __name__ == "__main__":
    print(reverse_string("python"))  # nohtyp

# Time Complexity: O(n)
# Space Complexity: O(n)
