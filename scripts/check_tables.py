"""Independent check of the statements on finite tables, without Lean.

Usage: python3 scripts/check_tables.py [NMAX]        (default 16, a few seconds)

It runs Algorithm 1 of the thesis (the greedy algorithm) for the patterns {0, 1, n}, 2 <= n <= NMAX,
writes the word b(n) in a table, and tests Conjectures 7.4.11, 7.4.12, 7.4.16 and 7.4.18 on every
row that exists, for the two table widths: "7.1.18" (n columns if n is even, n - 1 if n is odd)
and "n columns" (n columns for every n). The hypotheses are those of the Lean theorems.

This is plain computation, not a proof, and it shares no code with the Lean files.
"""
import sys


def greedy(n):
    """Algorithm 1: the entries B(n) of the compact canon modulo 2 with pattern A = {0, 1, n}."""
    pattern, entries, cover = (0, 1, n), [0], {}
    for a in pattern:
        cover[a] = 1
    i = 0
    while True:
        while cover.get(i, 0) == 1:      # first beat that is not covered exactly once modulo 2
            i += 1
        if i == entries[-1] + n + 1:     # stopping condition: max B + max A + 1
            return entries
        entries.append(i)
        for a in pattern:
            cover[i + a] = cover.get(i + a, 0) ^ 1


class Table:
    def __init__(self, n, width):
        self.n, self.width = n, width
        self.entries = set(greedy(n))
        self.rows = max(self.entries) // width + 1

    def row(self, r):
        """Row r, counted from 1, completed with 0s after the last entry."""
        start = (r - 1) * self.width
        return [int(start + i in self.entries) for i in range(self.width)]


def template(r):
    return 1 << r.bit_length()           # G(r) = 2^(floor(log2 r) + 1)


def d(m, n):
    return (m - n) & -(m - n)            # 2^(2-adic valuation of m - n)


def check(name, width, nmax):
    tables = {n: Table(n, width(n)) for n in range(2, nmax + 1)}
    assert all(t.rows >= n - 1 for n, t in tables.items()), "fewer than n - 1 rows"
    bad = {"7.4.11": [], "7.4.12": [], "7.4.16": [], "7.4.18 same parity": []}
    mixed = [0, 0]                       # 7.4.18, m - n odd: pairs tested, pairs where it holds
    for n, t in tables.items():
        for r in range(1, t.rows + 1):
            row, g = t.row(r), template(r)
            if any(row[i] != row[i % g] for i in range(t.width)):
                bad["7.4.12"].append((n, r))
            if g <= t.width and (sum(row[:g]) % 2 == 1) != (r & (r + 1) == 0):
                bad["7.4.11"].append((n, r))
    for n, t in tables.items():
        for m in range(n + 1, nmax + 1):
            u, k = tables[m], d(m, n)
            assert u.rows >= k + 1, "row d + 1 missing in the larger table"
            for r in range(1, min(k, t.rows) + 1):
                if t.row(r) != u.row(r)[:t.width]:
                    bad["7.4.16"].append((n, m, r))
            if k + 1 <= t.rows:
                holds = all(x != y for x, y in zip(t.row(k + 1), u.row(k + 1)))
                if (m - n) % 2 == 0:
                    if not holds:
                        bad["7.4.18 same parity"].append((n, m))
                else:
                    mixed[0] += 1
                    mixed[1] += holds
    print(f"{name}, 2 <= n < m <= {nmax}")
    for key, failures in bad.items():
        print(f"  {key}: {'no failure' if not failures else failures}")
    print(f"  7.4.18 different parities: holds for {mixed[1]} of {mixed[0]} pairs")
    return not any(bad.values()), mixed


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    four = Table(4, 4)
    assert sorted(four.entries) == [0, 2, 5, 6, 8, 9, 10]            # B(4), Example 7.1.19
    assert [four.row(r) for r in (1, 2, 3)] == [[1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 1, 0]]
    ok1, mixed1 = check("Definition 7.1.18", lambda n: 2 * (n // 2), nmax)
    ok2, mixed2 = check("n columns for every n", lambda n: n, nmax)
    expected = ok1 and ok2 and mixed1[1] == 0 and mixed2[1] == mixed2[0]
    print("as expected" if expected else "UNEXPECTED")
    sys.exit(0 if expected else 1)


if __name__ == "__main__":
    main()
