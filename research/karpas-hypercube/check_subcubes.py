from itertools import combinations
from math import comb

def components(n, deleted):
    live = set(range(1 << n)) - set(deleted)
    while live:
        u = live.pop()
        stack = [u]; part = {u}
        while stack:
            x = stack.pop()
            for i in range(n):
                y = x ^ (1 << i)
                if y in live:
                    live.remove(y); part.add(y); stack.append(y)
        yield part

def covers(n, k, part):
    for J in combinations(range(n), k):
        mask = sum(1 << i for i in J)
        roots = {x & ~mask for x in part}
        if not any(all((root | s) in part for s in range(1 << n) if s & ~mask == 0) for root in roots):
            return False
    return True

if __name__ == '__main__':
    total = 0
    for n in range(5):
        for k in range(n+1):
            count = 0
            for size in range(1 << (n-k)):
                for deleted in combinations(range(1 << n), size):
                    assert any(covers(n,k,C) for C in components(n,deleted)), (n,k,deleted)
                    count += 1
            expected = sum(comb(1 << n,s) for s in range(1 << (n-k)))
            assert count == expected
            total += count
            deleted = {x for x in range(1 << n) if x & ((1 << k)-1) == 0}
            assert len(deleted) == 1 << (n-k)
            assert not any(covers(n,k,C) for C in components(n,deleted))
            print(f'n={n} k={k} strict cases={count} sharpness=PASS')
    print(f'Total: {total} strict cases; no counterexamples')
