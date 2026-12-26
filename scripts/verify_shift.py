# SPDX-License-Identifier: Apache-2.0
"""Independent integer checks for the two shifted recurrence bounds."""
from itertools import count


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def admissible(N, prev_scaled, a):
    return 0 <= a < N and a * a - N <= 2 * (N - a) * (prev_scaled - a)


def largest(N, prev_scaled):
    # For 0 <= a < N the defect at a+1 minus that at a equals
    # 2*(N+prev_scaled-a)-1 > 0. The feasible values form an initial interval.
    lo, hi = 0, N
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if admissible(N, prev_scaled, mid):
            lo = mid
        else:
            hi = mid
    check(admissible(N, prev_scaled, lo) and not admissible(N, prev_scaled, hi),
          (N, prev_scaled, lo, hi))
    return lo


def small():
    tested = legal = 0
    for p in range(3, 14):
        for n in count(1):
            N = p ** n
            if N > 1000:
                break
            for b in range(1 + N // p):
                top = 0
                for a in range(N):
                    tested += 1
                    if not admissible(N, p * b, a):
                        continue
                    legal += 1
                    top = a
                    for k in (n, n + 1):
                        if k * b <= 2 * (N // p):
                            check((k + 1) * a <= 2 * N, (p, n, k, a, b))
                check(top == largest(N, p * b), (p, n, b, top))
    print(f"Small steps: {tested} candidate pairs, {legal} admissible, both shifts checked.")


def paths():
    # At fixed a the right side increases with b. Choosing the largest
    # predecessor therefore gives the largest feasible next term.
    for p in range(3, 65):
        for shift in (1, 2):
            b = p - 1 if shift == 1 else 1
            for n in range(1, 65):
                N = p ** n
                if n == 1 and shift == 1:
                    a = b  # No restriction on R(0). Use the strict-size maximum.
                else:
                    a = largest(N, p * b)
                check((n + shift) * a <= 2 * N, (p, n, shift, a))
                b = a
    print("124 extremal paths through dimension 64 passed.")


def controls():
    check(largest(3, 3) == 2 and 3 * 2 == 2 * 3 and 4 * 2 > 2 * 3, "shift three")
    check(largest(5, 5 * 10) == 4 and 3 * 4 > 2 * 5, "missing dimension-zero cap")
    N = 3 ** 5
    check(not admissible(N, 3 * (3 ** 4 - 1), N - 1) and 5 * (N - 1) > 4 * N,
          "missing increment")
    print("Three false extensions rejected.")


if __name__ == "__main__":
    small()
    paths()
    controls()
