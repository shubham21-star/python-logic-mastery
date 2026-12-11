# Problem: Check whether brackets are balanced using a stack.

def is_valid(text):
    stack = []
    pairs = {")": "(", "]": "[", "}": "{"}

    for char in text:
        if char in "([{":
            stack.append(char)

        elif char in pairs:
            if not stack or stack.pop() != pairs[char]:
                return False

    return not stack

if __name__ == "__main__":
    print(is_valid("{[]}"))  # True
    print(is_valid("([)]"))  # False

# Time Complexity: O(n)
# Space Complexity: O(n)
