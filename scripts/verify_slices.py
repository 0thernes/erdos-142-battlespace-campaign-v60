"""Exhaust small affine spaces and compare slice identities with direct 3-AP counts."""

from itertools import product


def require(test, label):
    if not test:
        raise ValueError(label)


def slices(p, n, points):
    profiles = []
    for direction in product(range(p), repeat=n):
        if not any(direction):
            continue
        row = [0] * p
        for x in points:
            row[sum(a * b for a, b in zip(x, direction)) % p] += 1
        profiles.append(row)
    return profiles


def check(p, n, a, triples, rows):
    size = p ** n
    require(len(rows) == size - 1, "directions")
    square = energy = 0
    for row in rows:
        require(len(row) == p and min(row) >= 0 and sum(row) == a, "partition")
        d = [p * c - a for c in row]
        square += sum(t * t for t in d)
        energy -= sum(d[r] * d[s] * d[(2 * s - r) % p]
                      for r in range(p) for s in range(p))
    require(square == p * (p - 1) * a * (size - a), "Parseval")
    require(energy == p * p * (p - 1) * (a ** 3 - size * triples), "energy")
    if a == triples and 0 < a < size:
        high = max(map(max, rows))
        require(a * a - size <= 2 * (size - a) * (p * high - a), "increment")


def sweep(p, n, previous, expected):
    space = list(product(range(p), repeat=n))
    best = count = 0
    for mask in range(1 << len(space)):
        points = {v for i, v in enumerate(space) if mask & (1 << i)}
        a = len(points)
        triples = sum(tuple((2 * s - r) % p for r, s in zip(x, y)) in points
                      for x in points for y in points)
        rows = slices(p, n, points)
        check(p, n, a, triples, rows)
        if triples == a:
            count += 1
            require(max(map(max, rows)) <= previous, "slice size")
            best = max(best, a)
    size = p ** n
    require(best == expected, "maximum")
    require(best ** 2 - size <= 2 * (size - best) * (p * previous - best), "recurrence")
    print(f"p={p}, n={n}: {1 << size} subsets, {count} progression-free, maximum {best}")
    return best


def negative_controls():
    # The last mutation keeps both the row sum and all squared deviations.
    def corrupt(kind):
        rows = slices(7, 1, {(0,), (1,), (3,)})
        if kind == "directions":
            rows.pop()
        elif kind == "partition":
            rows[0][0] += 1
        elif kind == "Parseval":
            rows[0][0] += 1
            rows[0][1] -= 1
        else:
            rows[0][2], rows[0][3] = rows[0][3], rows[0][2]
        return rows

    for kind in ("directions", "partition", "Parseval", "energy"):
        try:
            check(7, 1, 3, 3, corrupt(kind))
        except ValueError as exc:
            require(str(exc) == kind, f"wrong rejection for {kind}")
        else:
            raise ValueError(f"missed mutation in {kind}")
    print("All four corruptions rejected for the intended reason.")


if __name__ == "__main__":
    r1 = sweep(3, 1, 1, 2)
    sweep(3, 2, r1, 4)
    sweep(5, 1, 1, 2)
    sweep(7, 1, 1, 3)
    negative_controls()
