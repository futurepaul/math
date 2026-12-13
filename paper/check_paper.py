#!/usr/bin/env python3
"""Reproduce the small finite calculations from paper.md, Python 3.10+.

Uses only the standard library. The larger one-slack sealing queries are
separate computer-assisted results, checked by the Lean development.
"""

import re
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import xor
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. This program checks results with assert.")
paper = Path(__file__).with_name("paper.md").read_text(encoding="utf-8")
cases = {
    (4, 5): (12, 103),
    (5, 5): (13, 112),
    (5, 6): (16, 375),
    (6, 6): (17, 381),
    (7, 7): (22, 1483),
}


def table(section):
    return paper.split("### " + section + ".", 1)[1].split(chr(96) * 3)[1].strip()


def tensors():
    rows = table("A.1").split("\n\n")
    assert len(rows) == len(cases)
    for section, ((a, b), (size, _)) in zip(rows, cases.items()):
        name, *lines = section.splitlines()
        assert name.split() == [str(a), "x", str(b), "(" + str(size), "gates)"]
        entries = [
            tuple(int(h, 16) for h in s.split("/"))
            for line in lines
            for s in line.split()
        ]
        assert len(entries) == size
        assert all(
            0 < u < 1 << a and 0 < v < 1 << b and 0 < w < 1 << (a + b - 1)
            for u, v, w in entries
        )
        for i, j in product(range(a), range(b)):
            assert reduce(
                xor, (w for u, v, w in entries if u >> i & 1 and v >> j & 1), 0
            ) == 1 << (i + j)
        print(f"{a} x {b}: {size} gates, {a * b * (a + b - 1)} coefficient identities")


def bit(mask, i):
    return (mask >> i) & 1


def transpose(mask, cols):
    return sum(((c & mask).bit_count() & 1) << j for j, c in enumerate(cols))


def maps(a, b):
    # Binomial coefficient (t choose i) is odd iff i is a submask of t.
    P = [
        sum(1 << (j + i) for i in range(t + 1) if i & t == i)
        for j, k in [(0, a), (a, b)]
        for t in range(k)
    ]
    R = [1 << (j + k - t - 1) for j, k in [(0, a), (a, b)] for t in range(k)]
    return [P, R] + (
        [[1 << ((i + a) % (2 * a)) for i in range(2 * a)]] if a == b else []
    )


def orbit(a, b, h):
    generators = maps(a, b)
    seen = {h}
    queue = [h]
    while queue:
        h = queue.pop()
        for g in generators:
            v = transpose(h, g)
            if v not in seen:
                seen.add(v)
                queue.append(v)
    return seen


def auxiliary():
    expected = {
        "44a": (21, 204),
        "35a": (5, 21),
        "45b": (39, 202),
        "44b": (10, 108),
        "55c": (82, 810),
        "45c": (19, 111),
        "56d": (128, 720),
        "55d": (26, 270),
        "67e": (452, 2598),
    }
    fields = re.split(r"(?m)^(\d\d[a-e])$", table("A.2"))
    assert fields[1::2] == list(expected)
    accepted = {}
    for key, body in zip(fields[1::2], fields[2::2]):
        a, b = map(int, key[:2])
        reps = [int(h, 16) for h in body.split()]
        covered = {0}
        for h in reps:
            images = orbit(a, b, h)
            assert min(images) == h and h < 1 << (a + b) and covered.isdisjoint(images)
            covered.update(images)
        assert (len(reps), len(covered) - 1) == expected[key]
        accepted[key] = covered
    print("All nine auxiliary orbit counts agree.")
    return accepted


def affine_mask(form, d):
    return sum((form(1 << i) ^ form(0)) << i for i in range(d))


def exceptional():
    # Seven free bits in the order in the slice table.
    rows = re.findall(r"^\| (1[234]) \| [^|]+ \| ([0-9, ]+) \|$", paper, re.M)
    assert [int(k) for k, _ in rows] == [12, 13, 14]
    allowed = {int(k): set(map(int, s.split(","))) for k, s in rows}
    assert [len(v) for v in allowed.values()] == [25, 3, 2]

    def substitute(z, index, c, d):
        s, t = bit(z, 2), bit(z, 6)
        left, right = {
            12: (t ^ d, s ^ c),
            13: (s ^ t ^ d, s ^ c),
            14: (t ^ d, s ^ t ^ c ^ d),
        }[index]
        return left | ((z & 3) << 1) | (right << 3) | ((z >> 2) << 4)

    def test(l):
        def w(z):
            x = substitute(z, index, c, d)
            return (
                (bit(x, 0) & bit(x, 4))
                ^ (bit(x, 3) & bit(x, 8))
                ^ ((x & l).bit_count() & 1)
            )

        for index, c, d in product(allowed, range(2), range(2)):
            if affine_mask(w, 7) in allowed[index]:
                return True
        return False

    Z = {h for h in range(512) if test(h)}
    assert len(Z) == 480
    P, R = maps(4, 5)
    for l in set(range(512)) - Z:
        for k in range(512):
            assert transpose(k, P) in Z or transpose(transpose(l ^ k, R), P) in Z
    print(
        "Exceptional slice: 480 passing tails, zero failures on 32 x 512 remaining pairs."
    )
    return Z


def restrictions():
    W = auxiliary()
    Z = exceptional()
    for (a, b), (_, count) in cases.items():
        remaining = set(range(1, 1 << (a + b)))
        reps = 0
        while remaining:
            remaining -= orbit(a, b, next(iter(remaining)))
            reps += 1
        assert reps == count

        def one(l):
            x, y = l & ((1 << a) - 1), l >> a
            for c in range(2):
                if a == b:
                    row = W[{5: "45b", 6: "56d", 7: "67e"}[a]]
                    if ((x >> 1) | ((y ^ c) << (a - 1))) in row or (
                        (y >> 1) | ((x ^ c) << (a - 1))
                    ) in row:
                        return True
                elif a == 4:
                    if ((x ^ c) | ((y >> 1) << a)) in W["44a"] or (
                        (x >> 1) | ((y ^ c) << (a - 1))
                    ) in W["35a"]:
                        return True
                elif ((x ^ c) | ((y >> 1) << a)) in W["55c"]:
                    return True
            return False

        def two(l):
            if a == 4:
                return l in Z
            if a == 7:
                # Every six-by-six normal and the entire domain are available.
                return (l >> 1) & 4095 in range(4096)
            row = W[{(5, 5): "44b", (5, 6): "45c", (6, 6): "55d"}[(a, b)]]
            for c, d in product(range(2), repeat=2):
                first = (l >> 1) & ((1 << (a + b - 2)) - 1)
                second = (l & ((1 << (a - 1)) - 1)) | ((l >> (a + 1)) << (a - 1))
                if (
                    first ^ (c << (a - 1)) ^ (d << (a - 2)) in row
                    or second ^ c ^ (d << (a + b - 3)) in row
                ):
                    return True
            return False

        N = 1 << (a + b)
        counts = sum(map(one, range(N))), sum(map(two, range(N)))
        assert counts == (N, 480 if a == 4 else N)
        print(f"{a} x {b}: {reps} full orbits, passing tail counts {counts}")


def span(b):
    s = [0]
    for z in b:
        s += [u ^ z for u in s]
    return s


def basis(rows):
    d = {}
    for z in rows:
        while z:
            k = z.bit_length()
            if k not in d:
                d[k] = z
                break
            z ^= d[k]
    return [d[i] for i in sorted(d, reverse=True)]


def rem(x, b):
    for z in b:
        if x >> (z.bit_length() - 1) & 1:
            x ^= z
    return x


def rnk(m):
    return len(basis([(m >> i) & 15 for i in range(4)]))


def four():
    """The calculation in Section 8.2, using packed 256-bit truth tables."""
    X = [sum(1 << j for j in range(256) if j >> i & 1) for i in range(8)]
    Q = [0 for k in range(7)]
    for i in range(4):
        for j in range(4):
            Q[i + j] ^= X[i] & X[j + 4]
    allq = span(Q)
    t = [i for i in range(128) if (i >> 2 ^ i >> 4) & 1 == 0]

    def wedge(a, b):
        for i, j in combinations(range(4), 2):
            for k, l in combinations(range(4), 2):
                if (
                    (a >> (i + k) & b >> (j + l))
                    ^ (a >> (i + l) & b >> (j + k))
                    ^ (b >> (i + k) & a >> (j + l))
                    ^ (b >> (i + l) & a >> (j + k))
                ) & 1:
                    return 1
        return 0

    assert all(wedge(a, b) for a in t[1:] for b in range(128) if b not in t)
    T = X + basis([allq[i] for i in t])
    V = X + basis([allq[i] for i in range(128) if rnk(i) == 1])
    B = basis(T)
    assert (len(T), len(V)) == (14, 11)
    D = rem(Q[2], B)

    def planes(U):
        rows = [[rem(u & v, B) for v in U] for u in U]
        for j in range(1, len(U)):
            for c in range(1 << j, 2 << j):
                w = [0] * j
                for k in range(j + 1):
                    if c >> k & 1:
                        w = [x ^ y for x, y in zip(w, rows[k])]
                yield from span(w)[1:]

    Z = basis(X + [X[i] & X[j] for i, j in combinations(range(8), 2)])
    S = set(planes(V))
    S = {z for z in S if rem(z, Z)}
    assert len(S) == 671644
    assert all(x ^ D not in S for x in planes(T))

    def pol(u, v):
        return sum((v if (u >> i & 1) else 0) << (8 * i) for i in range(8)) ^ sum(
            (u if (v >> i & 1) else 0) << (8 * i) for i in range(8)
        )

    A = [0] * 7
    for i in range(4):
        for j in range(4):
            A[i + j] ^= pol(1 << i, 16 << j)
    M = span(A)
    forms = {pol(u, v) for u in range(1, 256) for v in range(1, 256) if u < v < u ^ v}
    assert len(forms) == 10795
    assert Counter(
        len(basis([m for m in M if m in forms or m ^ z in forms]))
        for z in forms - set(M)
    ) == {3: 10678, 4: 84, 5: 30}
    print("Four coefficients: F = L = 0, |S| = 671644. All 10792 outside ranks agree.")


if __name__ == "__main__":
    tensors()
    restrictions()
    four()
    print("The large sealing certificates are checked separately in Lean.")
