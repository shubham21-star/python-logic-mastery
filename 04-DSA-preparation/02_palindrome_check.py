# Problem: Check whether a string is a palindrome.

def is_palindrome(text):
    text = text.lower().replace(" ", "")
    return text == text[::-1]

if __name__ == "__main__":
    print(is_palindrome("madam"))  # True
    print(is_palindrome("hello"))  # False

# Time Complexity: O(n)
# Space Complexity: O(n)
