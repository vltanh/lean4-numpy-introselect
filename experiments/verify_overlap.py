"""Check a left partition for all orders of eight keys with a mixed body."""
from itertools import permutations, product

def first_pass(order):
    a = list(order)
    last = len(a)-1
    mid = last//2
    if a[last] < a[mid]: a[last],a[mid] = a[mid],a[last]
    if a[last] < a[0]: a[last],a[0] = a[0],a[last]
    if a[0] < a[mid]: a[0],a[mid] = a[mid],a[0]
    a[mid],a[1] = a[1],a[mid]
    i,j = 1,last
    pivot = a[0]
    while True:
        i += 1
        while a[i] < pivot: i += 1
        j -= 1
        while a[j] > pivot: j -= 1
        if i > j: break
        a[i],a[j] = a[j],a[i]
    a[0],a[j] = a[j],a[0]
    assert j == pivot and i == j+1
    return pivot, a[:j]

def main():
    n, b = 8, 4
    tested, retained, fast_pivot = 0, 0, 0
    for order in permutations(range(n)):
        pivot, left = first_pass(order)
        for body in product([False, True], repeat=b):
            slow = {v for v, flag in zip(order, (True, *body, True, True, True)) if flag}
            endpoint = min(order[0],order[-1])
            assert len(slow.intersection(left)) >= sum(v < endpoint for v in slow)
            assert all(v in slow for v in left[b+1:])
            tested += 1
            if pivot >= b+2:
                assert left[0] in slow and left[-1] in slow
                fast_pivot += int(pivot not in slow)
                retained += 1
    print("Overlapping classes:",tested,"states,",retained,"deep cuts,",fast_pivot,"deep fast pivots.")

if __name__ == '__main__':
    main()
