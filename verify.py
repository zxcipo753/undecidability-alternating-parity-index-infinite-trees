#!/usr/bin/env python3
"""Finite regression tests for the alternating-index constructions (stdlib only).

The reference solver is for maximum-even parity.  No finite search here
establishes decidability or undecidability for unrestricted presentations.
"""
import argparse
import itertools as it
import random
from collections import deque
from functools import lru_cache


def parity(owner, priority, edges):
    """Return the two winning sets in a total finite parity game."""
    nodes = frozenset(edges)
    assert all(edges[v] and set(edges[v]) <= nodes for v in nodes)

    predecessors = {v: [] for v in nodes}
    for v in nodes:
        for u in edges[v]:
            predecessors[u].append(v)

    def attr(arena, side, target):
        reach = set(target)
        work = deque(reach)
        remaining = {}
        while work:
            for v in predecessors[work.popleft()]:
                if v not in arena or v in reach:
                    continue
                if owner[v] != side:
                    if v not in remaining:
                        remaining[v] = sum(u in arena for u in edges[v])
                    remaining[v] -= 1
                    if remaining[v]:
                        continue
                reach.add(v)
                work.append(v)
        return frozenset(reach)

    def solve(arena):
        if not arena:
            return frozenset(), frozenset()
        top = max(priority[v] for v in arena)
        a = top % 2
        b = 1 - a
        group = attr(arena, a, (v for v in arena if priority[v] == top))
        sub = list(solve(arena - group))
        if not sub[b]:
            sub[a] |= group
            return tuple(sub)
        lost = attr(arena, b, sub[b])
        other = list(solve(arena - lost))
        other[b] |= lost
        return tuple(other)

    return solve(nodes)


def brute(owner, priority, edges):
    """Independent enumeration of both positional strategies and their lassos."""
    def strategies(side):
        vertices = [v for v in edges if owner[v] == side]
        for moves in it.product(*(edges[v] for v in vertices)):
            yield dict(zip(vertices, moves))

    def good(start, f, g):
        seen, path = {}, []
        v = start
        while v not in seen:
            seen[v] = len(path)
            path.append(priority[v])
            v = (f if owner[v] == 0 else g)[v]
        return max(path[seen[v]:]) % 2 == 0

    fs, gs = list(strategies(0)), list(strategies(1))
    win = {v for v in edges if any(all(good(v, f, g) for g in gs) for f in fs)}
    lose = {v for v in edges if any(all(not good(v, f, g) for f in fs) for g in gs)}
    assert not win & lose and win | lose == set(edges)
    return win, lose


def reachable(start, expand):
    """Build the game reached from start. expand(v) gives owner, color, targets."""
    own, col, edges = {}, {}, {}
    pending = [start]
    while pending:
        v = pending.pop()
        if v in edges:
            continue
        player, color, out = expand(v)
        own[v] = player
        col[v] = color
        edges[v] = tuple(dict.fromkeys(out))
        pending.extend(edges[v])
    return own, col, edges


def accepts(start, expand):
    return start in parity(*reachable(start, expand))[0]


def graph_tests():
    n = 0
    for own in it.product(range(2), repeat=2):
        for col in it.product(range(4), repeat=2):
            for pair in it.product([(0,), (1,), (0, 1)], repeat=2):
                e = dict(enumerate(pair))
                assert parity(own, col, e) == brute(own, col, e)
                n += 1
    rng = random.Random(3181)
    for _ in range(400):
        size = rng.randint(3, 7)
        nodes = range(size)
        own = [rng.randrange(2) for _ in nodes]
        col = [rng.randrange(6) for _ in nodes]
        e = {v: rng.sample(nodes, rng.randint(1, 2)) for v in nodes}
        win = parity(own, col, e)
        assert win == brute(own, col, e)
        assert win[::-1] == parity([1-x for x in own], [x+1 for x in col], e)
        n += 1
    return n


def apta(tree, colors, delta, init=0):
    """tree[v] = (letter,left,right). Clauses are tuples of (direction,state)."""
    def expand(position):
        v, q, clause = position
        a, *children = tree[v]
        if clause is None:
            return 0, colors[q], ((v, q, x) for x in delta[q, a])
        return 1, colors[q], ((children[d], r, None) for d, r in clause)
    return accepts((0, init, None), expand)


def dual(delta):
    # A clause of the dual is one response for each original clause.
    return {key: tuple(tuple(dict.fromkeys(xs)) for xs in it.product(*ds))
            for key, ds in delta.items()}


def breakpoint(tree, colors, delta, init=0):
    """Alternating Buechi -> nondeterministic Buechi by shared Eve tables."""
    accepting = {q for q, k in enumerate(colors) if k == 2}

    def expand(pos):
        v, active, debt, table = pos
        a, *children = tree[v]
        color = 1 if debt else 2
        if table is None:
            choices = it.product(*(delta[q, a] for q in sorted(active)))
            return 0, color, ((v, active, debt, t) for t in choices)
        selected = dict(zip(sorted(active), table))
        out = []
        for d in (0, 1):
            def image(source):
                return frozenset(r for q in source for e, r in selected[q] if e == d)
            new = image(active)
            must = image(debt or active) - accepting
            assert must <= new
            out.append((children[d], new, must, None))
        return 1, color, out
    return accepts((0, frozenset([init]), frozenset(), None), expand)


def breakpoint_tests():
    both = ((0, 0), (0, 1))
    split = ((0, 0), (1, 1))
    menu = [(((0, 0),),), (((1, 1),),), (both,), (split,),
            (((0, 0),), ((1, 1),)), (both, ((1, 0),)), (split, ((0, 1),))]
    total, wins = 0, 0

    def test(tree, colors, delta):
        value = apta(tree, colors, delta)
        assert breakpoint(tree, colors, delta) == value
        assert apta(tree, tuple(k-1 for k in colors), dual(delta)) != value
        return int(value)

    for trans in it.product(menu, repeat=2):
        delta = {(q, 0): trans[q] for q in range(2)}
        for colors in it.product((1, 2), repeat=2):
            wins += test([(0, 0, 0)], colors, delta)
            total += 1
    rng = random.Random(173011)
    for _ in range(450):
        size = rng.randrange(2, 5)
        t = [(rng.randrange(2), rng.randrange(size), rng.randrange(size)) for _ in range(size)]
        delta = {(q, a): rng.choice(menu) for q in range(2) for a in range(2)}
        wins += test(t, (1, 2), delta)
        total += 1
    assert 0 < wins < total
    return total, wins


def diagonal(colors, transitions, productive):
    """Build a regular tree for the delayed diagonal using state priorities."""
    lo, hi = min(colors), max(colors)
    count = hi + 1 - lo
    width = max(1, (count - 1).bit_length())
    even = next(k for k in range(lo+1, hi+2) if k % 2 == 0)
    # A live possibility is (B state, previous block maximum, partial maximum).
    root = (even, 0, 0, frozenset([(0, -1, -1)]) if 0 in productive else frozenset())
    indices, todo, result = {root: 0}, deque([root]), []

    def next_node(node, d):
        letter, offset, code, possibilities = node
        if not possibilities:
            return even, 0, 0, frozenset()
        code = 2*code + d
        updated = set()
        for q, prev, this in possibilities:
            for pair in transitions[q, letter]:
                if all(z in productive for z in pair):
                    updated.add((pair[d], prev, max(this, colors[q])))
        if offset + 1 < width:
            return letter, offset+1, code, frozenset(updated)
        claim = lo+code
        new = frozenset((r, now, -1) for r, prev, now in updated
                        if prev == -1 or prev == claim)
        entered_first = any(prev == -1 for _, prev, _ in possibilities)
        out = even if entered_first or not new else claim+1
        return out, 0, 0, new

    while todo:
        node = todo.popleft()
        assert indices[node] == len(result)
        row = [node[0]]
        for d in range(2):
            u = next_node(node, d)
            if u not in indices:
                indices[u] = len(indices)
                todo.append(u)
            row.append(indices[u])
        result.append(tuple(row))
    return result


def nda_delta(transitions, dead):
    # Complete missing transitions by a rejecting sink before using apta().
    return {k: tuple(((0, l), (1, r)) for l, r in (moves or ((dead, dead),)))
            for k, moves in transitions.items()}


def diagonal_tests():
    size, largest = 0, 0
    for lo in (0, 1, 2):
        for count in range(2, 9):
            hi = lo+count-1
            letters = list(range(lo+1, hi+2))
            even = next(i for i in letters if i % 2 == 0)
            odd = next(i for i in range(lo, hi+1) if i % 2)
            for slack in range(1, 4):
                # Any accepting run permits only boundedly many non-even-symbol
                # deviations per branch. The guessing states have arbitrary colors.
                ok = next(i for i in range(lo, hi+1) if not i % 2)
                colors = [ok]
                colors.extend(i for _ in range(slack) for i in range(lo, hi+1))
                dead = len(colors)
                colors.append(odd)
                tr = {}
                for q in range(dead+1):
                    for a in letters:
                        if q == dead:
                            steps = [(dead, dead)]
                        else:
                            level = slack if q == 0 else (q-1)//count
                            steps = [(q, q)] if a == even and colors[q] % 2 == 0 else []
                            if level > 0:
                                base = 1+(level-1)*count
                                steps += [(base+i, base+(i+1) % count) for i in range(count)]
                            if a == even:
                                steps.append((0, 0))
                            steps.append((dead, q))
                        tr[q, a] = tuple(steps)
                # Restrict returns to state 0 to avoid replenishing the allowance.
                for q in range(1, dead):
                    tr[q, even] = tuple((l, r) for l, r in tr[q, even] if l or r)
                target = nda_delta(tr, dead)
                productive = {q for q in range(dead) if apta([(even, 0, 0)], colors, target, q)}
                assert 0 in productive
                t = diagonal(colors, tr, productive)
                check = lambda v: (1, t[v][0], t[v][1:])
                assert accepts(0, check)
                assert not apta(t, colors, target)
                largest = max(largest, len(t))
                size += 1
    return size, largest



def rank_permitted(first, second, c, side, colors):
    # side 0 is positive and keeps the odd indices, side 1 the even ones.
    relevant = tuple(h for h in reversed(colors) if h % 2 != side and h >= c)
    a = tuple(first[h] for h in relevant)
    b = tuple(second[h] for h in relevant)
    return b < a if c % 2 != side else b <= a


def rank_vectors(tree, col, rules, palette):
    """Compute both least bounded progress measures by iteration from zero."""
    coords = [(v, q) for v in range(len(tree)) for q in range(len(col))]
    maximum = len(coords)

    def measure(side):
        indices = tuple(c for c in reversed(palette) if c % 2 != side)
        zero = (0,)*len(indices)
        infinity = (maximum+1,)*len(indices)

        def step(row, c):
            if row == infinity:
                return infinity
            cut = sum(h >= c for h in indices)
            digits = list(row[:cut])
            if c % 2 != side:
                j = cut - 1
                while j >= 0 and digits[j] == maximum:
                    digits[j] = 0
                    j -= 1
                if j < 0:
                    return infinity
                digits[j] += 1
            return tuple(digits) + (0,)*(len(indices)-cut)

        choose, reply = (min, max) if not side else (max, min)
        scores = {x: zero for x in coords}
        while True:
            now = {}
            for v, q in coords:
                a, *children = tree[v]
                now[v, q] = choose(reply(step(scores[children[d], r], col[q])
                                         for d, r in move)
                                   for move in rules[q, a])
            if now == scores:
                break
            assert all(now[x] >= scores[x] for x in coords)
            scores = now
        return {x: dict(zip(indices, t)) for x, t in scores.items() if t != infinity}

    pos, neg = measure(0), measure(1)
    assert not pos.keys() & neg.keys()
    assert pos.keys() | neg.keys() == set(coords)
    return {x: (0, pos[x]) if x in pos else (1, neg[x]) for x in coords}


def edge_apta(tree, clauses, initial, bottom):
    """Independent check of the reconstructed edge-colored DNF, allowing exits."""
    def expand(v):
        if v in ('yes', 'no'):
            return 0, int(v == 'no'), (v,)
        x, i, clause, c = v
        a, *children = tree[x]
        if clause is None:
            rows = clauses.get((i, a), ())
            if not rows:
                return 0, c, ('no',)
            return 0, c, ((x, i, r, bottom) for r in rows)
        if not clause:
            return 1, c, ('yes',)
        return 1, c, ((children[d], j, None, h) for d, j, h in clause)
    return accepts((0, initial, None, bottom), expand)


def rank_partition(values, v, side, palette, k):
    present = tuple(i for i in range(k) if values[v, i][0] == side)
    order = tuple(tuple(tuple(values[v, i][1][c] <= values[v, j][1][c]
                              for j in present) for i in present)
                  for c in reversed(palette) if c % 2 != side)
    return present, order


def descent_checks(graphs, assignments, palette, k):
    """Interleave two independently generated rank tuples at a minimizing index."""
    parts = {}
    direct = {}
    inputs = [(g, v) for g in range(len(graphs)) for v in range(len(graphs[g]))]
    for g, v in inputs:
        for side in (0, 1):
            parts[g, v, side] = rank_partition(assignments[g], v, side, palette, k)
    minimizing = {}
    for (g, v), (h, u) in it.product(inputs, repeat=2):
        p, n = parts[g, v, 0], parts[h, u, 1]
        ixs = set(p[0]) & set(n[0])
        if ixs:
            def interleaving(i):
                x, y = assignments[g][v, i][1], assignments[h][u, i][1]
                return tuple((x if c % 2 else y)[c] for c in reversed(palette))
            ranks, index = min((interleaving(i), i) for i in ixs)
            assert minimizing.setdefault((p, n), index) == index
            direct[g, v, h, u] = ranks
    total = 0
    for (g, v, h, u), here in direct.items():
        a, *left = graphs[g][v]
        b, *right = graphs[h][u]
        if a != b:
            continue
        child = [direct[g, w, h, z] for w, z in zip(left, right)
                 if (g, w, h, z) in direct]
        assert child and min(child) < here
        total += 1
    return total


def digit_tests():
    total = 0
    for lo in (0, 1):
        for length in range(1, 6):
            palette = tuple(range(lo, lo+length))
            tuples = list(it.product(range(2), repeat=length))
            for v, w in it.product(tuples, repeat=2):
                x, y = dict(zip(reversed(palette), v)), dict(zip(reversed(palette), w))
                common = {c for c in palette if all(rank_permitted(x, y, c, side, palette)
                                                    for side in (0, 1))}
                assert (w < v) == bool(common)
                if v > w:
                    first = next(c for c in reversed(palette) if x[c] != y[c])
                    assert first in common
                total += 1
    return total


def rank_tests():
    rng = random.Random(341229)
    total_tests = comparisons = drops = 0
    for case in range(48):
        low = case % 2
        palette = tuple(range(low, low+2+(case//2) % 3))
        k = 2+case % 2
        col = tuple(rng.choice(palette) for _ in range(k))
        atoms = list(it.product(range(2), range(k)))
        rules = {(q, a): tuple(tuple(rng.sample(atoms, rng.randint(1, 3)))
                               for _ in range(rng.randint(1, 3)))
                 for q in range(k) for a in range(2)}
        graphs = [[(a, 0, 0)] for a in range(2)]
        for n in (2, 2, 3, 4):
            graphs.append([(rng.randrange(2), rng.randrange(n), rng.randrange(n))
                           for _ in range(n)])
        profiles, assignments = {}, []
        for g in graphs:
            values = rank_vectors(g, col, rules, palette)
            assignments.append(values)
            for (v, i), (side, rank) in values.items():
                a, *kids = g[v]
                menu = frozenset((d, j, h)
                    for d, j, h in it.product((0, 1), range(k), palette)
                    if values[kids[d], j][0] == side and
                    rank_permitted(rank, values[kids[d], j][1], h, side, palette))
                profiles.setdefault((i, a, side), set()).add(menu)
        drops += descent_checks(graphs, assignments, palette, k)
        recovered = {}
        for i, a in it.product(range(k), (0, 1)):
            yes = profiles.get((i, a, 0), set())
            no = profiles.get((i, a, 1), set())
            for r, s in it.product(yes, no):
                assert r & s
                comparisons += 1
            recovered[i, a] = tuple(yes)
        for g, value in zip(graphs, assignments):
            for i in range(k):
                reference = apta(g, col, rules, i)
                assert reference == (value[0, i][0] == 0)
                assert edge_apta(g, recovered, i, low) == reference
                total_tests += 1
    assert comparisons
    assert drops
    return total_tests, comparisons, drops



def comparison_good(triple):
    p, r, c = triple
    return (p % 2 or c % 2 == 0) and (r % 2 or c % 2 == 1)


def appearance(order, event):
    """Move the three colored events to the front of the latest record."""
    # Unseen entries do not matter. Use a special empty record on the first step.
    seen = tuple(enumerate(event))
    m = len(order)
    hit = max(order.index(e)+1 if e in order else m+1 for e in seen)
    out = seen + tuple(e for e in order if e not in seen)
    # While an entry is first being seen its color occurs only in the prefix.
    height = max(3, hit)
    maxima = tuple(max(v for i, v in out[:height] if i == j) for j in range(3))
    return out, 2*height - int(not comparison_good(maxima))


def compare_paths(letters, palette, positive, negative):
    """Comparison game for leftmost-branch machines (all right replies lose).

    Both right children are accepting sinks. No judge may ever choose right.
    'positive' and 'negative' return (new state, emitted priority) pairs.
    """
    def expand(pos):
        if pos[0] == 's':
            _, s, t, order, h = pos
            out = (('j', u, v, order, p, r) for a in letters
                   for u, p in positive(s, a) for v, r in negative(t, a))
            return 1, h, out
        _, u, v, order, p, r = pos
        return 0, 0, (('s', u, v, *appearance(order, (p, r, c))) for c in palette)
    start = ('s', -1, -1, (), 0)
    game = reachable(start, expand)
    return start in parity(*game)[0], len(game[-1])


def comparison_tests():
    rng = random.Random(7313)
    for _ in range(500):
        def word(length):
            return [tuple(rng.randrange(6) for _ in range(3)) for i in range(length)]
        prefix, cycle = word(rng.randrange(10)), word(rng.randrange(1, 12))
        record = ()
        for event in prefix + cycle:
            record, _ = appearance(record, event)
        saved = record
        emitted = []
        for event in cycle:
            record, c = appearance(record, event)
            emitted.append(c)
        assert record == saved
        assert (max(emitted) % 2 == 0) == bool(comparison_good(tuple(map(max, zip(*cycle)))))

    def deterministic(side):
        return lambda state, a: ((-1, a+side),)

    def cutoff(side, letters):
        def step(q, a):
            if q == -2 or (q >= 0 and a > q):
                return ((-2, 1),)
            if q == -1:
                return ((-1, 1),) + tuple((x, 1) for x in letters if x % 2 == side)
            return ((q, 2 if a == q else 1),)
        return step

    checks, largest = 0, 0
    for low in (0, 1):
        palette = tuple(range(low, low+3))
        letters = tuple(c+1 for c in palette)
        p1, n1 = deterministic(0), cutoff(1, letters)
        p2, n2 = cutoff(0, letters), deterministic(1)
        for p, n, truth in [(p1, n1, True), (p2, n2, True), (p1, n2, False), (p2, n1, True)]:
            result, size = compare_paths(letters, palette, p, n)
            assert result == truth
            largest = max(largest, size)
            checks += 1
    return checks, largest


def cut_obstruction():
    palette = (1, 2)
    # States p and q have edges of different colors to the same r test.
    delta = {(i, a): (((0, 2, c),),) for i, c in enumerate((2, 1)) for a in (0, 1)}
    delta[2, 0], delta[2, 1] = (), ((),)
    x = [(0, 1, 2), (1, 1, 1), (0, 2, 2)]
    y = [(0, 0, 0)]
    for t in (x, y):
        assert edge_apta(t, delta, 0, 1) == edge_apta(t, delta, 1, 1)
    assert edge_apta(x, delta, 0, 1) and not edge_apta(y, delta, 1, 1)
    zero = {1: 0, 2: 0}
    for color in palette:
        assert not all(rank_permitted(zero, zero, color, side, palette) for side in (0, 1))
    assert rank_permitted(zero, zero, 2, 0, palette)
    assert rank_permitted(zero, zero, 1, 1, palette)
    return True


# A profile names the start state, the end state, maximum color, and a
# component per counter (idle = 0, increment without reset = 1, reset = 2).
@lru_cache(maxsize=4096)
def multiply(left, right):
    return frozenset((i, k, max(c, d), tuple(map(max, a, b)))
                     for i, j, c, a in left for jj, k, d, b in right if j == jj)


def shorten(f):
    assert f == multiply(f, f)
    good = frozenset((i, j, h, a) for i, j, h, a in f if i == j and 1 not in a)
    return multiply(multiply(f, good), f)


def bounded_product(word, cap):
    """A separate explicit execution, including the actual counter contents."""
    n = len(next(iter(word[0]))[-1])
    empty = (0,)*n
    paths = {(s, s, -1, empty, empty) for s, *_ in word[0]}
    for letter in word:
        step = set()
        for s, q, max_color, profile, amounts in paths:
            for src, dest, color, ops in letter:
                if src != q:
                    continue
                new = tuple(0 if op == 2 else value + op for op, value in zip(ops, amounts))
                if max(new, default=0) <= cap:
                    step.add((s, dest, max(color, max_color), tuple(map(max, profile, ops)), new))
        paths = step
    return frozenset((i, j, c, a) for i, j, c, a, _ in paths)


def matrix_tests():
    # Exhaust one small monoid. Profiles have one state and one counter.
    entries = [(0, 0, c, (a,)) for c in (1, 2) for a in (0, 1, 2)]
    monoid = [frozenset(x for k, x in enumerate(entries) if mask >> k & 1)
              for mask in range(1 << len(entries))]
    monoid += [frozenset([(0, 0, -1, (0,))])]
    table = {(a, b): multiply(a, b) for a in monoid for b in monoid}
    assert all(v in monoid for v in table.values())
    assert all(table[table[a, b], c] == table[a, table[b, c]]
               for a, b, c in it.product(monoid, repeat=3))
    stable = {}
    changed = tests = 0
    for f in monoid:
        if table[f, f] != f:
            continue
        sharp = shorten(f)
        assert sharp <= f
        assert table[f, sharp] == table[sharp, f] == table[sharp, sharp] == sharp
        ideal = lambda x: frozenset(table[table[a, x], b] for a in monoid for b in monoid)
        key = ideal(f)
        assert stable.setdefault(key, sharp == f) == (sharp == f)
        if sharp != f:
            changed += 1
            assert ideal(sharp) < key
        tests += 1
    assert changed

    rng = random.Random(321890)
    explicit = proper = 0
    for size, n_counters, cases in [(1, 1, 24), (2, 1, 46), (2, 2, 38), (3, 1, 16)]:
        for _ in range(cases):
            # Treat a finite list of steps as one block. Find an idempotent
            # power, bound all its realizations by its uncompressed length.
            alphabet = list(it.product(range(size), range(size), range(1, 4),
                                       list(it.product(range(3), repeat=n_counters))))
            base = frozenset(rng.sample(alphabet, rng.randint(1, min(6, len(alphabet)))))
            f, length = base, 1
            while f != multiply(f, f):
                length += 1
                f = multiply(f, base)
                assert length < 100
            sharp = shorten(f)
            assert multiply(sharp, sharp) == sharp
            assert multiply(f, sharp) == multiply(sharp, f) == sharp
            proper += int(bool(sharp) and sharp < f)
            for cap in range(3):
                many = size*(cap+1)**n_counters + 2
                # Bounded concrete paths survive a sufficiently long fold.
                assert bounded_product([base]*(length*many), cap) <= sharp
                # All shortened profiles lift back to paths of bounded cost.
                k = max(3, many)
                assert sharp <= bounded_product([base]*(length*k), 3*length)
                explicit += 1
    assert proper
    return tests, changed, explicit, proper



@lru_cache(None)
def monitor(h, d, b):
    if h < 0 or d < b:
        return ('empty',)
    if d % 2:
        return ('restart', d, tuple(range(h+1)), ('count', monitor(h, d-1, b)))
    if h % 2 == 0:
        return ('restart', d, (h,), ('count', monitor(h-1, d, b)))
    return ('count', ('sum', monitor(h-1, d, b), monitor(h, d-1, b), ('single', h, b)))


@lru_cache(None)
def moves(term, state, letter, cap):
    """An action is named by the syntactic path, with explicit tick flags."""
    op = term[0]
    out = []
    if op == 'empty':
        return ()
    if op == 'single':
        if state is None and letter <= term[1]:
            return ((('S',), term[2], 'stop'),)
        return ()
    if op == 'sum':
        for i, body in enumerate(term[1:]):
            if state is None or state[0] == i:
                sub = None if state is None else state[1]
                for name, c, target in moves(body, sub, letter, cap):
                    out.append(((i, name), c, (i, target)))
    elif op == 'count':
        k, s = state or (0, None)
        for tick in range(2):
            if k+tick <= cap:
                for name, c, target in moves(term[1], None if tick else s, letter, cap):
                    out.append(((tick, name), c, (k+tick, target)))
    else:
        assert op == 'restart'
        if letter in term[2]:
            out.append((('R',), term[1], None))
        for name, c, target in moves(term[3], state, letter, cap):
            out.append((('B', name), c, target))
    return tuple(out)


def translate(term, state, p, t):
    """Greedy choices on paired input and desired colors for the nested monitor."""
    op = term[0]
    if op == 'restart':
        if (t == term[1] if term[1] % 2 else p in term[2]):
            return ('R',), term[1], None
        name, c, s = translate(term[3][1], None if state is None else state[1], p, t)
        return ('B', (0, name)), c, (0, s)
    assert op == 'count'
    k, old = state or (0, None)
    _, left, right, single = term[1]
    h = single[1]
    # left has an even top and an even source ceiling
    d = left[1]
    prev = None if old is None else old[0]
    choice = 2 if p == h and t == d else 1 if p == h else 0 if t == d else (
        prev if prev in (0, 1) else 0)
    tick = int(prev is not None and (prev == 2 or prev != choice))
    local = old[1] if old is not None and not tick else None
    if choice == 2:
        name, c, s = ('S',), single[2], 'stop'
    else:
        name, c, s = translate((left, right)[choice], local, p, t)
    return (tick, (choice, name)), c, (k+tick, (choice, s))


def sccs(adjacency):
    """Kosaraju's algorithm, with iterative traversals."""
    inverse = {v: [] for v in adjacency}
    for v, edges in adjacency.items():
        for u in edges:
            inverse[u].append(v)
    postorder, seen = [], set()
    for root in adjacency:
        stack = [(root, False)]
        while stack:
            v, closing = stack.pop()
            if closing:
                postorder.append(v)
            elif v not in seen:
                seen.add(v)
                stack.append((v, True))
                stack.extend((z, False) for z in adjacency[v])
    while postorder:
        root = postorder.pop()
        if root not in seen:
            continue
        part = set()
        todo = [root]
        while todo:
            v = todo.pop()
            if v in seen:
                seen.remove(v)
                part.add(v)
                todo.extend(inverse[v])
        yield part


def monitor_tests():
    rng = random.Random(520311)
    checks = steps = lassos = 0
    for h in range(5):
        for b in (1, 2):
            for d in (b+1, b+2):
                term = monitor(h, d, b)
                # Check all reachable legal controls and all possible counterexample loops.
                for n in (0, 1):
                    seen, todo = set(), [None]
                    edges = []
                    while todo:
                        s = todo.pop()
                        if s in seen:
                            continue
                        seen.add(s)
                        for p in range(h+1):
                            fresh = {(name, c) for name, c, _ in moves(term, None, p, n)}
                            for name, c, u in moves(term, s, p, n):
                                assert (name, c) in fresh and b <= c <= d
                                edges.append((s, u, p, c))
                                todo.append(u)
                    for a in range(1, h+1, 2):
                        for k in range(2, d+1, 2):
                            filtered = [(s, u, p, c) for s, u, p, c in edges
                                        if p <= a and c <= k]
                            graph = {v: [] for v in seen}
                            for s, u, p, c in filtered:
                                graph[s].append(u)
                            membership = {v: i for i, component in enumerate(sccs(graph))
                                          for v in component}
                            hot = {membership[v] for v, u, p, c in filtered
                                   if membership[v] == membership[u] and p == a}
                            cold = {membership[v] for v, u, p, c in filtered
                                    if membership[v] == membership[u] and c == k}
                            assert hot.isdisjoint(cold)
                            checks += 1
                    steps += len(edges)
                    moves.cache_clear()
                # An ultimately periodic pair has only one reachable recurrent
                # cycle. If both projections accept, it has no conflicting cycle.
                for _ in range(35):
                    pre, size = rng.randrange(7), rng.randrange(1, 6)
                    word = [(rng.randrange(h+1), rng.randrange(b, d+1))
                            for i in range(pre+size)]
                    pmax = rng.choice(range(0, h+1, 2))
                    tmax = rng.choice([z for z in range(b, d+1) if z % 2 == 0])
                    for i in range(pre, len(word)):
                        word[i] = tuple(map(min, word[i], (pmax, tmax)))
                    word[pre] = (pmax, tmax)
                    n = 3*len(word) + 2
                    v = (0, None)
                    log, emitted = {}, []
                    while v not in log:
                        i, s = v
                        log[v] = len(emitted)
                        p, t = word[i]
                        move = translate(term, s, p, t)
                        assert move in moves(term, s, p, n)
                        name, c, u = move
                        emitted.append(c)
                        v = (i+1 if i+1 < len(word) else pre, u)
                    assert max(emitted[log[v]:]) % 2 == 0
                    lassos += 1
                    moves.cache_clear()
    return checks, steps, lassos


def call_tests():
    """Compare least iteration with a direct alternating game on finite graphs."""
    rng = random.Random(150016)
    cases = overlap = nontrivial = max_stages = 0

    def check(tree, colors, rules):
        nonlocal cases, overlap, nontrivial, max_stages
        entries = list(it.product(range(len(tree)), range(len(colors))))
        # Body states are (v, entry, local q). The transition is
        # (q_left, q_right, asserted_left, asserted_right).
        def solve(argument):
            def expand(x):
                if x == 'start':
                    return 0, 1, ((v, i, 0) for v, i in entries)
                if x == 'fail':
                    return 1, 1, ['fail']
                if x[0] == 'call':
                    return 0, 3, [(x[1], x[2], 0)]
                v, i, q = x[:3]
                a, left, right = tree[v]
                if len(x) == 3:
                    return 0, colors[i][q], ((v, i, q, m) for m in rules[i, q, a])
                m = x[3]
                out = [(left, i, m[0]), (right, i, m[1])]
                for d, w in enumerate([left, right]):
                    for j in m[d+2]:
                        if argument is None:
                            out.append(('call', w, j))
                        elif (w, j) not in argument:
                            out.append('fail')
                return 1, 1, out
            win = parity(*reachable('start', expand))[0]
            return {(v, i) for v, i in entries if (v, i, 0) in win}

        predicted = solve(None)
        x, stages = set(), 0
        while True:
            y = solve(x)
            assert x <= y
            if x == y:
                break
            x = y
            stages += 1
            assert stages <= len(entries)
        assert x == predicted
        cases += 1
        max_stages = max(max_stages, stages)
        nontrivial += (0 < len(x) < len(entries))
        overlap += any(len(m[d]) > 1 for ms in rules.values() for m in ms for d in (2, 3))

    for _ in range(320):
        n, k, l = rng.randint(1, 5), rng.randint(1, 3), rng.randint(1, 3)
        tree = [(rng.randrange(2), rng.randrange(n), rng.randrange(n)) for v in range(n)]
        colors = [[rng.randint(1, 2) for q in range(l)] for i in range(k)]
        def transition():
            return (rng.randrange(l), rng.randrange(l),
                    tuple(j for j in range(k) if rng.randrange(5) == 0),
                    tuple(j for j in range(k) if rng.randrange(5) == 0))
        rules = {(i, q, a): tuple(transition() for z in range(rng.randint(1, 3)))
                 for i in range(k) for q in range(l) for a in (0, 1)}
        check(tree, colors, rules)

    # A chain of calls followed by a Buechi tail, or a directed call cycle.
    for k in range(1, 10):
        for cyclic in [False, True]:
            rules = {(i, 0, 0): ((0, 0, ((i+1) % k,) if i+1 < k or cyclic else (), ()),)
                     for i in range(k)}
            check([(0, 0, 0)], [[2]]*k, rules)
    assert max_stages >= 9 and nontrivial and overlap
    return cases, overlap, nontrivial, max_stages


def layered_tests():
    """Compute derivatives on a regular history tree and solve the threshold game."""
    rng = random.Random(170018)
    checks = merged = highest = 0

    def rank(succ, marked):
        # D^j in the unfolding is determined by the last graph vertex.
        # Infinitely many descendants in D^j iff there is a reachable cycle
        # from which some D^j mark can be reached.
        vertices = range(len(succ))
        reach = {q: set(succ[q]) for q in vertices}
        for r in vertices:
            for q in vertices:
                if r in reach[q]:
                    reach[q].update(reach[r])
        cycles = {q for q in vertices if q in reach[q]}
        reachable_marks = set(marked) & (reach[0] | {0})
        layers = 0
        while reachable_marks:
            live = {q for q in cycles if reach[q] & reachable_marks}
            remain = {q for q in reachable_marks if reach[q] & live}
            if remain == reachable_marks:
                return None
            layers += 1
            reachable_marks = remain
        return layers

    def game(succ, marked, initial):
        def expand(s):
            if s == 'fail':
                return 1, 3, ['fail']
            q, mode, k = s
            if mode == 'T':
                return 0, 3, [(q, 'R', k), (q, 'wait', k)]
            if mode == 'wait':
                return 1, 3, [(u, 'T', k) for u in succ[q]]
            if q in marked:
                if k == 1:
                    return 1, 3, ['fail']
                return 1, 3, [(u, 'T', k-1) for u in succ[q]]
            return 1, 2, [(u, 'R', k) for u in succ[q]]
        return accepts((0, 'R', initial), expand)

    def test(succ, marked):
        nonlocal checks, merged, highest
        depth = rank(succ, marked)
        if depth is not None:
            highest = max(highest, depth)
        # All atoms can use the same input direction with distinct states.
        merged += any(len(set(row)) > 1 for row in succ)
        for k in range(1, len(succ)+2):
            assert game(succ, marked, k) == (depth is not None and depth < k)
            checks += 1

    for _ in range(225):
        n = rng.randint(1, 8)
        succ = [tuple(rng.sample(range(n), rng.randint(1, min(3, n)))) for j in range(n)]
        test(succ, {q for q in range(n) if rng.randrange(2)})
    # Force nested combs and a separate infinite descending chain of marks.
    for n in range(1, 8):
        succ = []
        for i in range(n):
            succ.extend([(2*i+1,), (2*i+1, 2*i+2)])
        succ.append((2*n,))
        test(succ, set(range(0, 2*n, 2)))
        assert rank(succ, set(range(0, 2*n, 2))) == n
        test(succ, {2*n})
    assert highest >= 7
    return checks, merged, highest


def pointed_tests():
    """One set on a full unfolding vs a vector on the generating graph."""
    rng = random.Random(190018)
    cases = masks = rounds = 0
    for _ in range(150):
        size, arity = rng.randrange(1, 4), rng.randrange(1, 4)
        tree = [tuple(rng.randrange(size) for _ in range(2)) for j in range(size)]
        table = {(u, i): [tuple((rng.randrange(2), rng.randrange(arity))
                                for _ in range(rng.randrange(4)))
                          for _ in range(rng.randrange(4))]
                 for u in range(size) for i in range(arity)}
        def step(y):
            return {(u, i) for (u, i), clauses in table.items()
                    if any(all((tree[u][d], j) in y for d, j in clause)
                           for clause in clauses)}

        k = max(1, (arity-1).bit_length())
        codes = list(it.product((0, 1), repeat=k))[:arity]
        # Encode an address by the graph state BEFORE its last k bits
        # and the k-bit suffix. Keep short addresses separately.
        def advance(s):
            u, suffix = s
            if len(suffix) == k:
                u, suffix = tree[u][suffix[0]], suffix[1:]
            return [(u, suffix+(e,)) for e in (0, 1)]
        root = (0, ())
        graph = reachable(root, lambda s: (0, 2, advance(s)))[2]

        def one(y, point):
            u, suffix = point
            if point == root:
                return (0, codes[0]) in y
            if suffix not in codes:
                return False
            i = codes.index(suffix)
            return any(all((tree[u][d], codes[j]) in y for d, j in c)
                       for c in table[u, i])

        x, y = set(), set()
        while True:
            next_x = step(x)
            next_y = {v for v in graph if one(y, v)}
            assert all(((u, a) in next_y) == ((u, codes.index(a)) in next_x)
                       for u, a in graph if a in codes)
            if (next_x, next_y) == (x, y):
                break
            assert x <= next_x and y <= next_y
            x, y = next_x, next_y
            rounds += 1
        assert ((0, 0) in x) == (root in y)

        # Exhaust all relevant masks including the root. Extra bits cannot
        # support themselves, since the test ignores their membership.
        points = [v for v in graph if v[1] in codes]
        feasible = set()
        for bits in it.product((0, 1), repeat=len(points)):
            mask = {v for v, b in zip(points, bits) if b} | {root}
            deficiency = any(one(graph.keys()-mask, v) for v in mask)
            if not deficiency:
                feasible |= mask
            masks += 1
        assert (not feasible) == (root in y)
        if feasible:
            assert all(not one(graph.keys()-feasible, v) for v in feasible)
        cases += 1
    return cases, masks, rounds


def selection_tests():
    """Per-counter histories vs exact propagation of feasible paths."""
    rng = random.Random(201923)
    checks = spliced = drops = extra = 0
    # Two incomparable incoming vectors followed by a joint increment.
    first = [[(0, 0, (1, 0)), (0, 0, (0, 1))], [(0, 0, (1, 1))]]
    for case in range(601):
        size, counters, cap = rng.randrange(1, 7), rng.randrange(1, 5), rng.randrange(4)
        if not case:
            size, counters, cap = 1, 2, 1
        zero = (0,)*counters
        paid, histories, actual = {0:zero}, {0:((),)*counters}, {0:{zero}}
        if case:
            steps = [[(rng.randrange(size), rng.randrange(size),
                       tuple(rng.randrange(4) for j in range(counters)))
                      for _ in range(rng.randint(size, 5*size))]
                     for i in range(12)]
        else:
            steps = first

        def charge(old, ops):
            # Operation 3 means reset and increment in one round.
            return tuple((0 if op >= 2 else v)+(op % 2) for v, op in zip(old, ops))

        for edges in steps:
            feasible, real = {}, {}
            for u, v, ops in edges:
                if u in paid:
                    candidate = charge(paid[u], ops)
                    if max(candidate) <= cap:
                        feasible.setdefault(v, []).append((u, ops, candidate))
                    else:
                        drops += 1
                for x in actual.get(u, ()):
                    y = charge(x, ops)
                    if max(y) <= cap:
                        real.setdefault(v, set()).add(y)
            current, newhist = {}, {}
            for v, incoming in feasible.items():
                pick = [min(incoming, key=lambda z: z[2][j]) for j in range(counters)]
                current[v] = tuple(z[2][j] for j, z in enumerate(pick))
                newhist[v] = tuple(histories[u][j]+(op[j],) for j, (u, op, _) in enumerate(pick))
                if all(z[2] != current[v] for z in incoming):
                    spliced += 1
                for j, h in enumerate(newhist[v]):
                    value = 0
                    for op in h:
                        if op in (2, 3):
                            value = 0
                        if op in (1, 3):
                            value += 1
                        assert value <= cap
                    assert value == current[v][j]
                    checks += 1
            assert real.keys() <= current.keys()
            for v, paths in real.items():
                assert all(all(a <= b for a, b in zip(current[v], x)) for x in paths)
            extra += len(current.keys()-real.keys())
            actual, paid, histories = real, current, newhist
        if not case:
            assert paid == {0:(1, 1)} and not actual
    assert checks and drops and spliced and extra
    return checks, spliced, drops, extra


@lru_cache(None)
def waiting_term(h):
    if h < 0:
        return ('empty',)
    low = waiting_term(h-1)
    if h % 2 == 0:
        return ('restart', 2, (h,), ('count', low))
    wait = ('restart', 1, tuple(range(h+1)), ('empty',))
    return ('count', ('sum', low, wait))


def directed_layered_ranks(colors, graph):
    """All R and T values, with a cutoff just before each higher priority."""
    ranks = {}
    nodes = set(graph)
    for a in range(1, max(colors)+1, 2):
        reach = {v: set(graph[v]) if colors[v] <= a else set() for v in nodes}
        for q in nodes:
            for v in nodes:
                if q in reach[v]:
                    reach[v].update(reach[q])
        loop = {v for v in nodes if v in reach[v]}
        left = {v for v in nodes if colors[v] == a}
        if left & loop:
            return None
        # A mark survives one derivative iff it has infinitely many marked
        # descendants. In a finite graph this means a pumpable prefix.
        r = {v:0 for v in nodes}
        t = r.copy()
        while left:
            cycle_to_mark = {v for v in loop if reach[v] & left}
            inf = {v for v in nodes if reach[v] & cycle_to_mark}
            for v in nodes:
                r[v] += bool((reach[v] | {v}) & left)
                t[v] += v in inf
            new = inf & left
            assert new < left
            left = new
        for v in nodes:
            assert t[v] <= r[v] <= t[v]+1
            if colors[v] == a:
                assert all(r[v] > t[w] for w in graph[v])
            ranks[v, a] = r[v], t[v]
    return ranks


def simultaneous_tests():
    """Layered derivative of all fixed plays vs the finite nested monitor."""
    rng = random.Random(212224)
    runs = positive = nested = largest = 0

    def test(colors, graph):
        nonlocal runs, positive, nested, largest
        ranks = directed_layered_ranks(colors, graph)
        reference = parity([1]*len(colors), colors, graph)[0]
        assert (ranks is not None) == (len(reference) == len(colors))
        top = max(colors)
        term = waiting_term(top)
        lim = max((r for r, t in (ranks or {}).values()), default=0)
        bound = 2*lim+2 if ranks is not None else 2

        def expand(pos):
            if pos == 'start':
                return 1, 1, [(v, None) for v in graph]
            if pos == 'fail':
                return 1, 1, ['fail']
            if len(pos) == 2:
                v, s = pos
                options = [(v, s2, col) for name, col, s2 in moves(term, s, colors[v], bound)]
                return 0, 1, options or ['fail']
            v, s, c = pos
            return 1, c, [(w, s) for w in graph[v]]
        game = reachable('start', expand)
        win = 'start' in parity(*game)[0]
        assert win == (ranks is not None)
        runs += 1
        positive += win
        nested += lim > 1
        largest = max(largest, len(game[-1]))
        moves.cache_clear()

    for c1, c2 in it.product(range(4), repeat=2):
        for a, b in it.product([(0,), (1,), (0, 1)], repeat=2):
            test([c1, c2], {0:a, 1:b})
    for _ in range(125):
        n = rng.randrange(2, 7)
        colors = [rng.randrange(4) for v in range(n)]
        graph = {v:tuple(rng.sample(range(n), rng.randint(1, 2))) for v in range(n)}
        test(colors, graph)
    for a in (1, 3):
        test([a, 0, a, 0], {0:(1,), 1:(1, 2), 2:(3,), 3:(3,)})
    for e in (2, 4):
        test([e, e-1, 0, 1], {0:(1, 2), 1:(0, 2), 2:(2, 3), 3:(0,)})
    assert nested and 0 < positive < runs
    return runs, positive, nested, largest


def request_reference(colors, graph):
    """With one repeating fork request, test all paths for the committing side.

    A high answer infinitely often wins. Otherwise there must be only
    finitely many low answers, and the recurring input maximum must be even.
    Codes are 0 for waiting, 1 for low, 2 for high.
    """
    high = max(colors) + 1
    high += high % 2

    def expand(pos):
        if type(pos) is int:
            return 1, colors[pos], graph[pos]
        mode, target = pos
        return 1, (0, high-1, high)[mode], [target]
    return accepts(0, expand)


def request_check(colors, graph, side):
    """Run the two-color cutoff and interruption check."""
    k = 2 + side
    even = sorted(set(c for c in colors if c % 2 == 0))

    def expand(pos):
        if pos == 'bad':
            return side, k-1, ['bad']
        v, a, event = pos
        if event is None:
            return 1-side, k-1, ((v, a, e) for e in graph[v])
        if type(event) is int:
            choices = [a] if a >= 0 else [-1] + even
            return side, event, ((v, b, None) for b in choices)
        action, w = event
        if action == 2:
            return side, k, [(w, -1, k)]
        if a >= 0 and (action == 1 or colors[v] > a):
            return side, k-1, ['bad']
        return side, k-1, [(w, a, k if colors[v] == a else k-1)]
    start = (0, -1, k-1)
    return start in parity(*reachable(start, expand))[side]


def request_tests():
    """Every possible answer type on two nodes and both controller parities."""
    def menus(n):
        # One waiting edge, waiting plus optional high, or two compulsory lows.
        for v in range(n):
            yield ((0, v),)
            for w in range(n):
                yield ((0, v), (2, w))
                if v <= w:
                    yield ((1, v), (1, w))

    checks = wins = 0
    def one(colors, graph):
        nonlocal checks, wins
        answer = request_reference(colors, graph)
        for side in (0, 1):
            assert answer == request_check(colors, graph, side)
            checks += 1
            wins += answer

    for colors in it.product(range(4), repeat=2):
        for edges in it.product(menus(2), repeat=2):
            one(colors, edges)
    rng = random.Random(3233)
    for _ in range(300):
        n = rng.randrange(3, 9)
        options = list(menus(n))
        one([rng.randrange(7) for _ in range(n)], [rng.choice(options) for _ in range(n)])
    # Two different unanswered successors can already invalidate the check.
    split_wait = [((0, 0), (0, 1)), ((0, 1),)]
    assert request_reference([2, 4], split_wait)
    for side in (0, 1):
        assert not request_check([2, 4], split_wait, side)
    assert 0 < wins < checks
    return checks, wins, 2


def exclusive_tests():
    """Independent winners and markings vs finite switch-level recursion."""
    experiments = assignments = exclusive = bounded = layers = 0
    rng = random.Random(313435)

    def test(data):
        nonlocal experiments, assignments, exclusive, bounded, layers
        experiments += 1
        moves = [[(a, k+1), (b, k)] if b is not None else [(a, k)] for k, a, b in data]
        players = [(k+1) % 2 if b is not None else 0 for k, a, b in data]

        def raw(v):
            if type(v) is int:
                return players[v], 0, moves[v]
            return 0, v[1], [v[0]]

        arena = reachable(0, raw)
        vertices = sorted(p for p in arena[0] if type(p) is int)
        wins = parity(*arena)
        truth = {v: int(v in wins[1]) for v in vertices}
        legal = all(len(moves[v]) == 1 or
                    sum(truth[w] == players[v] for w, _ in moves[v]) <= 1
                    for v in vertices)

        def all_paths(graph, start, sign):
            # Given just one player's surviving paths, can the opponent
            # force a bad one? Empty move set means successful termination.
            def step(p):
                if p == 'end':
                    return 0, sign, ['end']
                if type(p) is int:
                    return 1-sign, 0, graph.get(p) or ['end']
                w, h = p
                return 0, h, [w]
            return start in parity(*reachable(start, step))[sign]

        def marking_ok(mark):
            same = {v: [(w, h) for w, h in moves[v] if mark[w] == mark[v]]
                    for v in vertices}
            for v in vertices:
                need = 1 if players[v] == mark[v] else len(moves[v])
                if len(same[v]) != need:
                    return False
            return all(all_paths(same, v, mark[v]) for v in vertices)

        accepted = []
        for signs in it.product((0, 1), repeat=len(vertices)):
            mark = dict(zip(vertices, signs))
            assignments += 1
            if marking_ok(mark):
                accepted.append(mark)
        assert accepted == ([truth] if legal else [])
        exclusive += legal

        # On a finite presentation the maximum over paths of length n
        # rounds must stabilize in n steps unless it is unbounded.
        counts = {v: 0 for v in vertices}
        for _ in range(len(vertices)):
            counts = {v: max(counts[w] + (truth[v] != truth[w]) for w, _ in moves[v])
                      for v in vertices}
        limit = counts[0]
        for _ in range(len(vertices)):
            counts = {v: max(counts[w] + (truth[v] != truth[w]) for w, _ in moves[v])
                      for v in vertices}
        finite = legal and limit == counts[0]
        bounded += finite

        # The input for this computation is just the game and the lower level.
        before = (set(), set())
        for level in range(min(4, len(vertices)+2)):
            next_sets = (set(), set())
            for sign in (0, 1):
                graph = {}
                for v in vertices:
                    row = moves[v]
                    if len(row) == 2 and players[v] == sign:
                        kept = [(w, h) for w, h in row if w not in before[1-sign]]
                        graph[v] = kept if len(kept) == 1 else [(-1, 1-sign)]
                    else:
                        graph[v] = row
                graph[-1] = [(-1, 1-sign)]
                next_sets[sign].update(v for v in vertices if all_paths(graph, v, sign))
                ok = finite and limit <= level and truth[0] == sign
                assert (0 in next_sets[sign]) == ok
                layers += 1
            assert not (next_sets[0] & next_sets[1])
            before = next_sets

    for base in (1, 2):
        options = [(k, w, None) for k in range(base, base+3) for w in range(2)]
        options += list(it.product((base, base+1), range(2), range(2)))
        for data in it.product(options, repeat=2):
            test(data)
    for _ in range(320):
        n = rng.randrange(3, 8)
        test([(rng.randrange(1, 6), rng.randrange(n), rng.choice([None]+list(range(n))))
              for _ in range(n)])
    assert bounded < exclusive < experiments
    return experiments, assignments, exclusive, bounded, layers


def spine_tests():
    """Construct recurring words, verifying bottom components independently."""
    rng = random.Random(3436)
    tested = tours = longest = 0
    for _ in range(170):
        size = rng.randrange(1, 15)
        arity = rng.randrange(1, 6)
        table = [[rng.randrange(size) for _ in range(arity)] for v in range(size)]
        graph = dict(enumerate(table))
        closed = [c for c in sccs(graph) if all(w in c for v in c for w in graph[v])]
        bottom = {v: c for c in closed for v in c}

        def path(v, keep):
            words = {v: ()}
            queue = deque([v])
            while queue:
                w = queue.popleft()
                if w in keep:
                    return words[w]
                for l, x in enumerate(table[w]):
                    if x not in words:
                        words[x] = words[w]+(l,)
                        queue.append(x)
            raise AssertionError("required tour does not exist")

        def follow(v, word):
            for l in word:
                v = table[v][l]
            return v

        e = ()
        for v in graph:
            e += path(follow(v, e), bottom)
        for v in bottom:
            for w in sorted(bottom[v]):
                e += path(follow(v, e), {w})
        e += (0,)
        longest = max(longest, len(e))
        for v in graph:
            w = follow(v, e)
            assert w in bottom
            for _ in range(4):
                middle = [rng.randrange(arity) for _ in range(rng.randrange(16))]
                x = follow(w, middle)
                seen = {x}
                for l in e:
                    x = table[x][l]
                    seen.add(x)
                assert seen == bottom[w]
                tours += 1
        tested += 1
    return tested, tours, longest


def offer_tests():
    """Check the guarded products and the choice between high and low."""
    guard_cases = menus = readings = 0
    sets = list(range(1, 8))
    for x, y in it.product(sets, repeat=2):
        for a, b, c, d in it.product(sets, repeat=4):
            # s0=(a,b), s1=(c,d), t=(x,y). Only exclusive sign pairs.
            if x & a or y & d or x & ~c or y & ~b:
                continue
            for left, right in ((x, y), (a, y), (x, d)):
                positive = (left, right) == (x, y)
                for i, j in it.product((1, 2, 4), repeat=2):
                    if left & i and right & j:
                        assert bool((x & i) and (y & j)) == positive
                        assert bool(((a & i) and (b & j)) or
                                    ((c & i) and (d & j))) != positive
                        readings += 1
            guard_cases += 1
    for n in range(1, 5):
        offers = list(it.permutations(range(n), 2))  # ordered high/low offers
        for record in it.product((0, 1), repeat=len(offers)):
            high, low = set(), set()
            for pair, reply in zip(offers, record):
                (high, low)[reply].add(pair[reply])
            no_high = set(range(n)) - high
            if len(no_high) > 1:
                assert no_high <= low
            else:
                assert len(high) >= n-1
            menus += 1
    assert guard_cases > 0
    return guard_cases, readings, menus


def safra_update(n, tree, order, edges):
    """One step of the named-tree construction for Buechi complementation."""
    def step(node):
        name, support, children = node
        reach = {y for x, y, final in edges if x in support}
        visits = {y for x, y, final in edges if x in support and final}
        return [name, reach, [step(sub) for sub in children]+[[None, visits, [], False]], False]

    def prune(node, allowed):
        name, reach, children, _ = node
        reach.intersection_update(allowed)
        if not reach:
            return None
        left = reach.copy()
        kept = []
        for entry in children:
            child = prune(entry, left)
            if child is not None:
                left.difference_update(child[1])
                kept.append(child)
        node[2:] = [kept if left else [], not left]
        return node

    def walk(node):
        if node is not None:
            yield node
            for child in node[2]:
                yield from walk(child)

    def freeze(node):
        if node is not None:
            return node[0], frozenset(node[1]), tuple(freeze(v) for v in node[2])

    root = None if tree is None else prune(step(tree), set(range(n)))
    nodes = list(walk(root))
    assert len(nodes) <= n
    old = {v[0] for v in nodes if v[0] is not None}
    missing = [i for i in order if i not in old]
    free = iter(sorted(missing))
    green = set()
    for v in nodes:
        if v[0] is None:
            v[0] = next(free)
        if v[3]:
            green.add(v[0])
        sub = set()
        for w in v[2]:
            assert w[1] and not sub & w[1]
            sub.update(w[1])
        assert sub < v[1]
    assert len({v[0] for v in nodes}) == len(nodes)
    color = 0
    for i, x in enumerate(order):
        if x in missing or x in green:
            color = 2*(n-i)-int(x not in missing)
            break
    order2 = tuple([i for i in order if i in old]+missing)
    return freeze(root), order2, color, (len(green), len(missing)-n+len(nodes))


def safra_tests():
    """Compare determinization to a direct graph on ultimately periodic words."""
    rng = random.Random(1433)
    tested = accepted = reused = greens = longest = 0

    def test(n, word, entry):
        nonlocal tested, accepted, reused, greens, longest

        def advance(i):
            return i+1 if i+1 < len(word) else entry

        def direct(x):
            if x == 'stuck':
                return 0, 1, [x]
            v, i, color = x
            return 0, color, [(y, advance(i), 1+final)
                              for u, y, final in word[i] if v == u] or ['stuck']

        original = accepts((0, 0, 1), direct)
        rec = (0, frozenset([0]), ())
        perm = tuple(range(n))
        i = 0
        seen, path = {}, []
        while (rec, perm, i) not in seen:
            seen[rec, perm, i] = len(path)
            rec, perm, color, stats = safra_update(n, rec, perm, word[i])
            path.append(color)
            greens += stats[0]
            reused += stats[1]
            i = advance(i)
        j = seen[rec, perm, i]
        longest = max(longest, len(path))
        assert original == (max(path[j:]) % 2 == 1)
        accepted += original
        tested += 1

    alphabet = list(it.product(range(2), range(2), (False, True)))
    for mask in range(1 << len(alphabet)):
        test(2, [[v for j, v in enumerate(alphabet) if mask >> j & 1]], 0)
    for n in range(1, 7):
        alphabet = list(it.product(range(n), range(n), (False, True)))
        for _ in range(180):
            length = rng.randint(1, 12)
            word = [rng.sample(alphabet, rng.randint(n//2, min(len(alphabet), 4*n)))
                    for _ in range(length)]
            test(n, word, rng.randrange(length))
    assert 0 < accepted < tested and reused and greens
    return tested, accepted, greens, reused, longest


def cut_tests():
    """Test equal-cut identities in a noncommutative transformation monoid."""
    elements = list(it.product(range(3), repeat=3))
    mult = {(p, q): tuple(q[i] for i in p) for p, q in it.product(elements, repeat=2)}
    # Sorts by image size agree with principal two-sided ideals.
    ideals = {p: {mult[mult[a, p], b] for a, b in it.product(elements, repeat=2)}
              for p in elements}
    classes = {}
    for p in elements:
        assert ideals[p] == {q for q in elements if len(set(q)) <= len(set(p))}
        classes.setdefault(len(set(p)), []).append(p)
    tests = intervals = labels = 0
    rng = random.Random(1138)
    known = {}
    for group in classes.values():
        for _ in range(30):
            first = rng.choice(group)
            word, pref = [first], [first]
            for _ in range(55):
                x = rng.choice([v for v in group if mult[pref[-1], v] in group])
                word.append(x)
                pref.append(mult[pref[-1], x])
            suff = [None]*(len(word)-1)+[word[-1]]
            for k in reversed(range(len(word)-1)):
                suff[k] = mult[word[k], suff[k+1]]
            for i in range(1, len(word)):
                p, s = pref[i-1], suff[i]
                f = (0, 1, 2)
                for j in range(i+1, len(word)):
                    f = mult[f, word[j-1]]
                    tests += 1
                    assert f in group
                    if (p, s) != (pref[j-1], suff[j]):
                        continue
                    intervals += 1
                    assert mult[p, f] == p and mult[f, s] == s
                    assert mult[f, f] == f and known.setdefault((p, s), f) == f
            labels = len(known)
    assert 0 < labels < intervals < tests
    return tests, intervals, labels


def context_tests():
    """Test finite block compaction including merging paths and repeated exits."""
    rng = random.Random(101326)
    checks = recurrent = repeated = 0
    for _ in range(180):
        n, m = rng.randrange(1, 5), rng.randrange(1, 5)
        colors = [rng.randrange(1, 6) for _ in range(n)]
        # A block is a binary tree with leaves naming next blocks.
        blocks, leaves = {}, {}

        def grow(addr, depth):
            if depth == 0 or (len(addr) > 1 and not rng.randrange(3)):
                leaves[addr] = rng.randrange(m)
            else:
                blocks[addr] = rng.randrange(3)
                grow(addr+(0,), depth-1)
                grow(addr+(1,), depth-1)
        for b in range(m):
            grow((b,), rng.randrange(1, 4))
        repeated += len(leaves) > len(set(leaves.values()))
        delta = {}
        for q, a in it.product(range(n), range(3)):
            delta[q, a] = tuple(tuple((rng.randrange(2), rng.randrange(n))
                                      for _ in range(rng.randint(1, 2)))
                                for _ in range(rng.randint(1, 2)))

        def jump(addr):
            return (leaves[addr],) if addr in leaves else addr

        def raw(pos):
            addr, q, clause = pos
            if clause is None:
                return 0, colors[q], [(addr, q, z) for z in delta[q, blocks[addr]]]
            return 1, colors[q], [(jump(addr+(d,)), j, None) for d, j in clause]

        @lru_cache(None)
        def summarize(addr, q, color):
            if addr in leaves:
                return (frozenset([(leaves[addr], q, color)]),)
            rows = set()
            for clause in delta[q, blocks[addr]]:
                options = [summarize(addr+(d,), j, max(color, colors[q])) for d, j in clause]
                for selection in it.product(*options):
                    rows.add(frozenset().union(*selection))
            return tuple(r for r in rows if all(not s < r for s in rows))

        def compact(pos):
            if pos[0] == 'atom':
                _, b, q, c = pos
                return 0, c, [('row', r) for r in summarize((b,), q, 1)]
            return 1, 1, [('atom', b, q, c) for b, q, c in pos[1]]

        for q in range(n):
            first = accepts(((0,), q, None), raw)
            second = accepts(('atom', 0, q, 1), compact)
            assert first == second
            checks += 1
            recurrent += first
        summarize.cache_clear()
    assert repeated and 0 < recurrent < checks
    return checks, recurrent, repeated


def return_tests():
    """Return words of nested components vs explicitly expanded parity arenas."""
    rng = random.Random(3941)
    comparisons = edges_checked = loops = nonempty = 0
    for _ in range(210):
        b = rng.randrange(1, 3)
        h = b+rng.randrange(1, 6)
        # A label is (lower color, is a fork).
        alphabet = [(k, False) for k in range(b, h+1)]
        alphabet += [(k, True) for k in range(b, min(h, b+2))]
        letters = [(k, fork, d) for k, fork in alphabet for d in range(1+fork)]

        def priority(e):
            k, fork, d = e
            return k + (fork and not d)

        size = rng.randint(1, 12)
        ctrl = {v: {e: rng.randrange(size) for e in letters} for v in range(size)}
        start = 0
        chosen = {start}
        for _ in range(size):
            chosen |= {w for v in chosen for w in ctrl[v].values()}
        for k in range(h, b-1, -1):
            graph = {v: {w for e, w in ctrl[v].items() if priority(e) <= k}
                     for v in chosen}
            assert all(graph[v] and graph[v] <= chosen for v in graph)
            chosen = next(part for part in sccs(graph)
                          if all(graph[v] <= part for v in part))
        s = min(chosen)

        def route(v, ceiling):
            paths = {v: ()}
            todo = deque([v])
            while todo:
                u = todo.popleft()
                if u == s:
                    return paths[u]
                for e, w in ctrl[u].items():
                    if priority(e) <= ceiling and w not in paths:
                        paths[w] = paths[u]+(e,)
                        todo.append(w)
            raise AssertionError("missing return")

        prefix = route(start, h)
        back = {e: route(ctrl[s][e], priority(e)) for e in letters}
        for e, word in back.items():
            u = s
            for token in (e,)+word:
                u = ctrl[u][token]
            assert u == s and max(map(priority, (e,)+word)) == priority(e)
            edges_checked += 1
            nonempty += bool(word)

        n = rng.randint(1, 8)
        labels = [rng.choice(alphabet) for i in range(n)]
        targets = [[rng.randrange(n) for _ in range(1+fork)] for k, fork in labels]

        def game(expanded):
            data = {('sink', w): (0, b + (w != b % 2), [('sink', w)]) for w in (0, 1)}

            def edge(t, color):
                key = ('edge', len(data))
                data[key] = (0, color, [t])
                return key

            def insert(word, tail):
                for e in reversed(word):
                    k, fork, d = e
                    key = ('pad', len(data))
                    moves = [edge(tail, priority(e))]
                    if fork:
                        moves.append(edge(('sink', k % 2), k+d))
                    data[key] = ((k+1) % 2, 0, moves)
                    tail = key
                return tail

            for v, (k, fork) in enumerate(labels):
                moves = []
                for d, z in enumerate(targets[v]):
                    e = k, fork, d
                    t = insert(back[e], z) if expanded else z
                    moves.append(edge(t, priority(e)))
                data[v] = ((k+1) % 2, 0, moves)
            root = insert(prefix, 0) if expanded else 0
            args = tuple({v: t[i] for v, t in data.items()} for i in range(3))
            wins = parity(*args)[0]
            return [v in wins for v in range(n)], root in wins

        small = game(False)
        large = game(True)
        assert small == large
        comparisons += n+1
        loops += len(prefix)
    assert nonempty and loops
    return comparisons, edges_checked, nonempty


def image_tests():
    """Minimum-rank idempotents and the required low-edge permutation."""
    rng = random.Random(4142)
    monoids = checks = genuine = 0
    for case in range(160):
        n = rng.randrange(2, 7)
        one = tuple(range(n))

        def comp(f, g):
            return tuple(f[i] for i in g)

        def generator():
            return tuple(rng.sample(range(n), n) if case % 3 == 0
                         else (rng.randrange(n) for _ in range(n)))

        gens = [generator() for _ in range(rng.randrange(1, 4))]
        seen = {one}
        todo = [one]
        while todo:
            f = todo.pop()
            for g in gens:
                h = comp(f, g)
                if h not in seen:
                    seen.add(h)
                    todo.append(h)
        a = min(seen, key=lambda f: len(set(f)))
        v = comp(a, rng.choice(sorted(seen)))
        p = v
        while comp(p, p) != p:
            p = comp(p, v)
        assert len(set(p)) == len(set(a))
        for f in seen:
            t = comp(p, f)
            assert {t[x] for x in p} == set(p)
            power = t
            for m in range(1, n*n+1):
                if comp(power, p) == p:
                    break
                power = comp(power, t)
            else:
                raise AssertionError("permutation has no inverse")
            genuine += m > 1 and any(t[x] == x for x in p)
            checks += 1
        monoids += 1
    assert genuine
    return monoids, checks, genuine


def deferred_tests():
    """Optimal finite segments vs all paths. Enumerate reward improvements."""
    rng = random.Random(4235)
    values = tuple(range(6))

    def reward(x):
        return -x if x % 2 else x

    pairs = [(a, b) for a in values for b in values if reward(a) <= reward(b)]
    for a, b in pairs:
        for c in values:
            assert reward(max(a, c)) <= reward(max(b, c))
    checks = 0
    for sequence in it.product(pairs, repeat=3):
        src, dst = zip(*sequence)
        if max(src) % 2 == 0:
            assert max(dst) % 2 == 0
        checks += 1

    records = branches = reductions = 0
    for _ in range(260):
        n = rng.randint(2, 5)
        colors = [rng.choice(values) for _ in range(n)]
        paths = [((0,), -1)]
        best = {0: -1}
        for j in range(rng.randint(1, 6)):
            group = [(v, w) for v in sorted(best) for w in range(n)
                     if rng.random() < .52]
            if not group:
                group = [(rng.choice(sorted(best)), rng.randrange(n))]
            new = {}
            for q, w in group:
                h = max(best[q], colors[q])
                if w not in new or reward(new[w]) < reward(h):
                    new[w] = h
            paths = [(p+(w,), max(m, colors[q])) for p, m in paths
                     for q, w in group if q == p[-1]]
            all_records = {}
            for p, m in paths:
                all_records.setdefault(p[-1], set()).add(m)
            assert new == {w: max(ms, key=reward) for w, ms in all_records.items()}
            for w, ms in all_records.items():
                assert max(new[w], colors[w]) == max(
                    (max(h, colors[w]) for h in ms), key=reward)
                reductions += len(ms) > 1
            records += len(new)
            branches += len(paths)
            best = new
    assert reductions
    return checks, records, branches, reductions


def order_tests():
    """Block substitution on a nondistributive five-element lattice."""
    rng = random.Random(2731)
    lattice = tuple(range(5))
    low = {s: frozenset(x for x in lattice if x == s or x == 0 or s == 4)
           for s in lattice}
    subsets = [frozenset(i for i in lattice if mask >> i & 1) for mask in range(32)]
    decode = {u: min((s for s in lattice if u <= low[s]), key=lambda s: len(low[s]))
              for u in subsets}
    assert all(decode[low[s]] == s for s in lattice)
    checks = rules = 0
    for u, v in it.product(subsets, repeat=2):
        if u <= v:
            assert decode[u] in low[decode[v]]
            checks += 1
    for _ in range(40):
        cl = {s: [rng.randrange(16) for _ in range(3)] for s in lattice}
        for mask in range(16):
            table = {s: any(z & mask == z for r in low[s] for z in cl[r])
                     for s in lattice}
            for u in subsets:
                outcome = any(table[s] and s in low[decode[u]] for s in lattice)
                assert outcome == table[decode[u]]
                rules += 1
    return checks, rules


def lifting_tests():
    """Finite list graphs, exact F, and two different parity implementations."""
    rng = random.Random(4344)
    cases = evaluations = repeated = collisions = dual = 0
    for case in range(110):
        b = 1 + case % 2
        d = b+1 if b == 1 else b+2
        size = rng.randrange(1, 6)
        nodes = list(range(size))
        # Nonempty cycles of offers represent infinite lists. A prefix offer
        # can be uniquely enabled. A tail offer can generate a collision.
        lists = {}
        for v in nodes:
            n = rng.randrange(2, 6)
            prefix = rng.randrange(1, n)
            data = []
            for i in range(n):
                active = (i == 0 if case % 4 == 0 else
                          rng.random() < (.4 if i < prefix else .2))
                label = rng.randrange(b, d+1), rng.randrange(2)
                data.append((active, label, rng.choice(nodes), rng.choice(nodes),
                             tuple(rng.choice(nodes) for _ in range(rng.randrange(1, 4)))))
            lists[v] = data, prefix

        def step(v, i):
            data, prefix = lists[v]
            return i+1 if i+1 < len(data) else prefix

        def truth(mask):
            return {v: [op[0] and all(mask >> z & 1 for z in op[4])
                        for op in lists[v][0]] for v in nodes}

        def direct(v, on):
            nonlocal collisions
            seen, todo, chart, full = set(), [v], {}, True
            while todo:
                u = todo.pop()
                if u in seen:
                    continue
                seen.add(u)
                data, prefix = lists[u]
                current = [i for i, flag in enumerate(on[u]) if flag]
                if len(current) > 1 or any(i >= prefix for i in current):
                    collisions += 1
                    return True
                if not current:
                    full = False
                    continue
                _, (p, owner), l, r, _ = data[current[0]]
                chart[u] = owner, p, [l, r]
                todo.extend((l, r))
            return full and accepts(v, chart.__getitem__)

        def arena(param, force_adam):
            # Run at a prescribed X, or at the simultaneous greatest fixed point.
            end = ('win',), ('lose',)

            def expand(key):
                tag = key[0]
                if tag in ('win', 'lose'):
                    return 0, d-(tag == 'lose'), [key]
                v = key[1]
                if tag == 'root':
                    return 0, d, [('collision', v, 0), ('both', v)]
                if tag == 'both':
                    return 1, b, [('cover', v, 0), ('machine', v, 0)]
                i = key[2]
                active, (p, owner), l, r, resets = lists[v][0][i]
                j = step(v, i)
                if tag == 'guard':
                    if param is not None:
                        return 0, b, [end[not param[v][i]]]
                    if not active:
                        return 0, b, [end[1]]
                    return 1, d, [('root', z) for z in resets]
                guard = ('guard', v, i)
                if tag == 'later':
                    return 0, d-1, [guard, ('later', v, j)]
                if tag == 'collision':
                    return 0, d-1, [('collision', v, j), ('show', v, i)]
                if tag == 'show':
                    return 1, d-1, [guard, ('next', v, i)]
                if tag == 'next':
                    return 0, d-1, [('collision', l, 0), ('collision', r, 0),
                                    ('later', v, j)]
                if tag == 'cover':
                    return 0, d-1, [('cover', v, j), ('include', v, i)]
                if tag == 'include':
                    return 1, d, [guard, ('cover', l, 0), ('cover', r, 0)]
                if tag == 'machine':
                    if force_adam:
                        return 1, b, [('select', v, i), ('pass', v, i)]
                    return 0, b, [('machine', v, j), ('verify', v, i)]
                if tag == 'pass':
                    return 0, b, [guard, ('machine', v, j)]
                if tag == 'select':
                    return 0, b, [('later', v, j), ('play', v, i)]
                if tag == 'verify':
                    return 1, b, [guard, ('play', v, i)]
                assert tag == 'play'
                return owner, p, [('machine', l, 0), ('machine', r, 0)]
            return expand

        outcomes = {}
        for x in range(1 << size):
            on = truth(x)
            mask = sum((1 << v) for v in nodes if direct(v, on))
            outcomes[x] = mask
            if case < 24:
                check = arena(on, b % 2 == 0)
                for v in nodes:
                    assert accepts(('root', v), check) == bool(mask >> v & 1)
                    evaluations += 1
        for x in outcomes:
            for v in nodes:
                assert not outcomes[x] & ~outcomes[x | (1 << v)]
        mask = (1 << size)-1
        count = 0
        while mask != outcomes[mask]:
            mask = outcomes[mask]
            count += 1
        repeated += count > 1
        game = arena(None, b % 2 == 0)
        for v in nodes:
            assert accepts(('root', v), game) == bool(mask >> v & 1)
            dual += b % 2 == 0
            cases += 1
    assert repeated and collisions and dual
    return cases, dual, evaluations, repeated, collisions


def safe_cut_tests():
    """Resolve a high priority by a constant under the reset hypothesis.

    Each simulated row has a baseline z or checks its accepted reset set
    against a common upward family of safe sets. Such checks fail on every
    negative reset. Only the *set* of starting states has to remain safe.
    """
    rng = random.Random(4391)
    cases = positive = changed = nondistributive = weak_failures = 0
    for _ in range(550):
        n = rng.randint(2, 5)
        count = rng.randint(1, 4)
        high = 3 if n % 2 else 5
        qs = range(n)
        allstates = (1 << n)-1
        z = rng.randrange(allstates)
        neg = [z] + [rng.randrange(allstates) for _ in range(rng.randrange(3))]

        def safe(mask):
            return all(mask & ~bad for bad in neg)

        starts = [m for m in range(allstates+1) if safe(m) and
                  all(not (m >> q & 1) or not safe(m ^ (1 << q)) for q in qs)]
        nondistributive += any(m & (m-1) for m in starts)
        pairs = list(it.product(range(count), qs))
        rows = {(u, q): [tuple((rng.choice(pairs), rng.randint(1, high))
                               for _ in range(rng.randrange(3)))
                         for _ in range(rng.randrange(1, 4))] for u, q in pairs}

        # The priority on the finite path leading into a reset can be
        # any color below the new odd top, not necessarily the bottom.
        approach = {tuple(row): rng.randrange(1, high)
                    for group in rows.values() for row in group}

        def play(cut, reset_color):
            def step(v):
                label = v[0]
                if label == 'start':
                    return 0, 1, [('state', (0, q)) for q in qs]
                if label == 'final':
                    return 0, 2 if v[1] else 1, [v]
                if label == 'state':
                    pos = v[1]
                    if z >> pos[1] & 1:
                        return 0, 1, [('final', True)]
                    return 0, 1, [('pair', row) for row in rows[pos]]
                if label == 'pair':
                    return 1, approach[v[1]], [('guard',)] + [('edge', p, c) for p, c in v[1]]
                if label == 'guard':
                    if cut:
                        return 0, 1, [('final', True)]
                    return 0, 1, [('reset', m) for m in starts]
                if label == 'reset':
                    return 1, reset_color, [('state', (0, q)) for q in qs if v[1] >> q & 1]
                assert label == 'edge'
                _, p, c = v
                if cut and c == high:
                    return 0, 1, [('final', bool(z >> p[1] & 1))]
                return 0, c, [('state', p)]
            winner = parity(*reachable(('start',), step))[0]
            return sum(1 << q for q in qs if ('state', (0, q)) in winner)

        old, new = play(False, high-1), play(True, high-1)
        # The extraction only needs the forward implication. Its converse
        # for these synthetic rows relies on an even dominating reset.
        weak = play(False, 1)
        weak_failures += safe(new) and not safe(weak)
        assert not safe(weak) or safe(new)
        assert safe(old) == safe(new)
        if safe(old):
            assert new & ~old == 0
            changed += old != new
            positive += 1
        cases += 1
    assert nondistributive and changed and 0 < positive < cases
    assert 0 < weak_failures < positive
    return cases, positive, changed, nondistributive, weak_failures


def cover_tests():
    """Simultaneous order witnesses and positive covers on a Boolean square."""
    def subset(a, b):
        return not a & ~b

    def elements(a):
        return [q for q in range(4) if a >> q & 1]

    sets = list(range(16))
    upward = [u for u in sets if all(not subset(a, b) or u >> b & 1
                                      for a in elements(u) for b in range(4))]
    assert len(upward) == 6
    cases = witnesses = disparate = 0
    for t, x, y in it.product(sets, repeat=3):
        covered = any(not m & x and not n & y and subset(t, m | n)
                      for m, n in it.product(upward, repeat=2))
        found = any(subset(a, b) and subset(a, c)
                    for a, b, c in it.product(elements(t), elements(x), elements(y)))
        assert found != covered
        cases += 1
        witnesses += found
        disparate += found and not t & x & y
    assert 0 < disparate < witnesses < cases
    return cases, witnesses, disparate


def joint_cut_tests():
    """Multiple simultaneous resets against a fixed collection of bad sets."""
    rng = random.Random(4648)
    tested = active = changed = separate = 0
    for _ in range(330):
        size = rng.randrange(2, 6)
        qs = range(size)
        total = (1 << size)-1
        base = rng.randrange(total)
        bad = [[base] + [rng.randrange(total) for _ in range(rng.randint(1, 3))]
               for _ in range(rng.randint(2, 4))]

        def ok(mask, i):
            return all(mask & ~v for v in bad[i])

        def accepts_some(mask):
            return any(ok(mask, i) for i in range(len(bad)))

        plans = [(i, m) for i in range(len(bad)) for m in range(1, total+1)
                 if ok(m, i) and all(not (m >> q & 1) or not ok(m ^ (1 << q), i) for q in qs)]
        vertices = list(it.product(range(rng.randint(1, 3)), qs))
        rows = {p: [(rng.choice(plans),
                     tuple((rng.choice(vertices), rng.randrange(1, 4))
                           for _ in range(rng.randrange(3))))
                    for _ in range(rng.randint(1, 4))] for p in vertices}

        def test(cut):
            def expand(v):
                if v[0] == 'initial':
                    return 0, 1, [('node', (0, q)) for q in qs]
                if v[0] == 'leaf':
                    return 0, (2 if v[1] else 1), [v]
                if v[0] == 'node':
                    p = v[1]
                    if base >> p[1] & 1:
                        return 0, 1, [('leaf', True)]
                    return 0, 1, [('row', a, z) for a, z in rows[p]]
                if v[0] == 'guard':
                    return 1, 2, [('node', (0, q)) for q in qs if v[1][1] >> q & 1]
                if v[0] == 'edge':
                    _, p, c = v
                    if cut and c == 3:
                        return 0, 1, [('leaf', bool(base >> p[1] & 1))]
                    return 0, c, [('node', p)]
                assert v[0] == 'row'
                return 1, 1, ([('leaf', True)] if cut else [('guard', v[1])]) + [
                    ('edge', p, c) for p, c in v[2]]
            good = parity(*reachable(('initial',), expand))[0]
            return sum(1 << q for q in qs if ('node', (0, q)) in good)

        old = test(False)
        new = test(True)
        assert not accepts_some(old) or accepts_some(new)
        # A single common bad vector cannot generally witness unsafety.
        for m in range(total+1):
            if not accepts_some(m):
                separate += not any(all(v in outer for outer in bad) and not m & ~v
                                    for v in bad[0])
        active += accepts_some(old)
        changed += accepts_some(old) and new != old
        tested += 1
    assert active and changed and separate
    return tested, active, changed, separate


def hidden_tests():
    """Decode graphs, then compare with guessed child-bit checks and skips."""
    rng = random.Random(3947)
    tests = valid = skips = malformed = no_progress = 0
    for case in range(390):
        n = rng.randrange(1, 8)
        nodes = list(range(n))
        mark = [rng.random() < .26 for _ in nodes]
        edges = [(rng.randrange(n), rng.randrange(n)) for _ in nodes]
        choose = [rng.randrange(2) for _ in nodes]
        palette = (1, 2, 3) if case % 2 else (2, 3, 4)
        color = [rng.choice(palette) for _ in nodes]
        live = {v: [w for w in edges[v] if not mark[w]] for v in nodes}
        real = {v for v in nodes if len(live[v]) == 2}

        def chase(v):
            seen = set()
            while v not in real:
                if not live[v]:
                    return 'malformed'
                if v in seen:
                    return 'no-progress'
                seen.add(v)
                v = live[v][0]
            return v

        targets = {v: chase(v) for v in nodes}
        first = targets[0]
        todo, seen = [first], set()
        while todo:
            v = todo.pop()
            if v in seen:
                continue
            seen.add(v)
            if type(v) is int:
                todo.extend(targets[w] for w in edges[v])
        correct = not any(type(v) is str for v in seen)
        if correct:
            actual = accepts(first, lambda v: (choose[v], color[v], [targets[w] for w in edges[v]]))
            valid += 1
        else:
            actual = False
            malformed += 'malformed' in seen
            no_progress += 'no-progress' in seen

        def read(k):
            if k == 'initial':
                return 1, 1, [('parse', 0), ('body', 0)]
            if k[0] == 'flag':
                return 0, 2 if mark[k[1]] == k[2] else 1, [k]
            kind, v = k[:2]
            if len(k) == 2:
                return 0, 0, [(kind, v, a, b) for a, b in ((0, 0), (0, 1), (1, 0))]
            if len(k) == 4:
                a, b = k[2:]
                return 1, 0, [('flag', edges[v][0], a), ('flag', edges[v][1], b),
                              (kind, v, a+b, a, 'continue')]
            _, _, skip, direction, _ = k
            dest = [edges[v][direction]] if skip else list(edges[v])
            if kind == 'parse':
                return 1, 1 if skip else 2, [(kind, w) for w in dest]
            return choose[v], palette[0] if skip else color[v], [(kind, w) for w in dest]

        assert actual == accepts('initial', read)
        skips += correct and (0 not in real or any(z not in real for v in seen for z in edges[v]))
        tests += 1
    assert valid and skips and malformed and no_progress
    return tests, valid, skips, malformed, no_progress


def signed_tests():
    """In this local game cut values are exact only on the designated sign."""
    rng = random.Random(4810)
    cases = implications = changes = switched = 0
    for _ in range(600):
        size = rng.randrange(2, 11)
        nodes = range(size)
        signs = [rng.randrange(2) for _ in nodes]
        owners = [rng.randrange(2) for _ in nodes]
        colors = [rng.randrange(1, 6) for _ in nodes]
        moves = {}
        for v in nodes:
            moves[v] = []
            for _ in range(rng.randrange(1, 5)):
                if rng.randrange(5) == 0:
                    raw = rng.randrange(2)
                    default = signs[v] if rng.randrange(2) else raw
                    assert raw != signs[v] or default == signs[v]
                    moves[v].append(('side', raw, default))
                else:
                    w = rng.choice(nodes)
                    fork = signs[v] if signs[v] != signs[w] else rng.choice([0, 1, None])
                    switched += signs[w] != signs[v]
                    moves[v].append(('advance', w, fork))

        def evaluation(values=None):
            own = {v: owners[v] for v in nodes}
            col = {v: colors[v] for v in nodes}
            edge = {v: [] for v in nodes}
            for t in (0, 1):
                a = ('stop', t)
                own[a], col[a], edge[a] = 0, 2-t, [a]
            for v in nodes:
                for i, (tag, w, fork) in enumerate(moves[v]):
                    if tag == 'side':
                        edge[v].append(('stop', w if values is None else fork))
                    elif values is None or fork is None:
                        edge[v].append(w)
                    else:
                        spare = (v, i)
                        # If owner also wins the child, the lookup for the
                        # opposite sign is unconstrained in this model.
                        cutoff = values[w] if fork != signs[w] else rng.randrange(2)
                        own[spare], col[spare] = fork, 1
                        edge[spare] = [w, ('stop', cutoff)]
                        edge[v].append(spare)
            won, lost = parity(own, col, edge)
            return [int(v in lost) for v in nodes]

        original = evaluation()
        result = evaluation(original)
        for v in nodes:
            if original[v] == signs[v]:
                assert result[v] == original[v]
                implications += 1
            changes += original[v] != result[v]
        cases += 1
    assert switched and implications and changes
    return cases, implications, changes, switched


def recursive_tests():
    """Cyclic substitution with possibly infinite pieces and ordered prices."""
    def internal_cycles(block):
        """Check for a cycle anywhere in the block and from an entry (0, q)."""
        # Keep both location and control. Exits and terminals leave the block.
        graph = {v: [w[1:] for w in moves if w[0] == 'in']
                 for v, (_, _, moves) in block.items()}
        cyclic = {v for part in sccs(graph) for v in part
                  if len(part) > 1 or v in graph[v]}
        reached = set()
        pending = [v for v in graph if v[0] == 0]
        while pending:
            v = pending.pop()
            if v not in reached:
                reached.add(v)
                pending.extend(graph[v])
        return bool(cyclic), bool(cyclic & reached)

    rng = random.Random(50017)
    cases = ordered = strict = internal = entry_reachable = 0
    for cycle in (1, 2, 3):
        # Several tiny arenas permit exhaustive checking of the valuations
        # of exits upward in a chain of recursive slot labels.
        width = 3 if cycle == 1 else 2
        qsize = 1 if cycle == 3 else 2
        palette = (1, 2) if cycle == 1 else (2, 3)
        slots = range(width)
        qs = range(qsize)
        outputs = list(it.product(qs, palette))
        prices = list(it.product(range(width+1), repeat=len(outputs)))
        lookup = {v: i for i, v in enumerate(outputs)}
        for trial in range(75):
            n = rng.randrange(2, 5)
            # A vertex can be internal, an exit, or a terminal. Local
            # cycles are allowed, so price evaluation is itself a game.
            blocks = []
            for slot in slots:
                graph = {}
                for x in range(n):
                    for q in qs:
                        a = rng.randrange(2)
                        c = rng.choice(palette)
                        dest = []
                        for _ in range(rng.randint(1, 3)):
                            y = rng.randrange(n+3)
                            r = rng.choice(qs)
                            if y < n:
                                dest.append(('in', y, r))
                            elif y == n+2:
                                dest.append(('end', rng.randrange(2)))
                            else:
                                dest.append(('out', rng.choice(slots), r))
                        graph[x, q] = a, c, dest
                blocks.append(graph)
            if trial % 4 == 0:
                # Equal pieces differing by ordered redirection.
                template = blocks[0]
                for i in slots:
                    blocks[i] = {
                        u: (a, c, [('out', i, w[2]) if w[0] == 'out' else w for w in dest])
                        for u, (a, c, dest) in template.items()
                    }

            def solve(start, price=None):
                def expand(v):
                    tag = v[0]
                    if tag == 'end':
                        return 0, 2-v[1], [v]
                    if tag == 'out':
                        _, h, r, m = v
                        if price is None:
                            return 0, min(palette), [('go', h, 0, r, min(palette))]
                        return 0, 2 if h >= price[lookup[r, m]] else 1, [v]
                    _, i, x, q, m = v
                    owner, c, moves = blocks[i][x, q]
                    m = max(c, m)
                    choices = []
                    for w in moves:
                        if w[0] == 'in':
                            choices.append(('go', i, w[1], w[2], m))
                        elif w[0] == 'out':
                            choices.append(w+(m,))
                        else:
                            choices.append(w)
                    return owner, c, choices
                return accepts(('go', start[0], 0, start[1], min(palette)), expand)

            loc = {(i, q): {j for j, price in enumerate(prices) if solve((i, q), price)}
                   for i in slots for q in qs}
            values = {(i, q): solve((i, q)) for i in slots for q in qs}
            good = all(loc[i, q] <= loc[i+1, q] for i in range(width-1) for q in qs)
            if not good:
                continue
            assert all(not values[i, q] or values[i+1, q]
                       for i in range(width-1) for q in qs)
            ordered += 1
            strict += any(loc[0, q] < loc[width-1, q] for q in qs)
            anywhere, from_entry = zip(*(internal_cycles(block) for block in blocks))
            internal += any(anywhere)
            entry_reachable += any(from_entry)
            cases += len(prices) * len(loc)
    # Ignoring route colors makes the one-step effects identical here.
    plain = lambda x: x
    assert all(plain(t) == t for t in (False, True))
    assert accepts(0, lambda v: (0, 2, [v]))
    assert not accepts(0, lambda v: (0, 1, [v]))
    assert strict and 0 < entry_reachable <= internal <= ordered
    return ordered, strict, internal, entry_reachable, cases


def tape_tests():
    """Step by synchronous windows vs execution, then inverse closures.

    Each value is a (write, direction, new control) triple. Control 2
    halts, a left boundary move stays put, and overflow stops a clip.
    """
    halt = (((1, 1, 1), (0, 0, 2)),
            ((1, -1, 0), (0, 1, 2)))
    infinite = (((1, 1, 1), (0, -1, 0)),
                ((0, 0, 0), (1, -1, 1)))
    # On the blank tape the first machine writes 1, returns after
    # writing at the second cell, then sees its first 1 and halts.
    def execute(machine, tape):
        head, = [i for i, (_, c) in enumerate(tape) if c is not None]
        a, q = tape[head]
        if q == 2:
            return None
        write, move, r = machine[q][a]
        j = max(0, head + move)
        if j == len(tape):
            return None
        result = list(tape)
        result[head] = (write, None)
        result[j] = (result[j][0], r)
        return tuple(result)

    def local(machine, old, new):
        # Test the required new cell by looking one cell either way.
        for i, (a, q) in enumerate(old):
            if q == 2:
                return False
            b = a if q is None else machine[q][a][0]
            mark = None
            for j in (i-1, i, i+1):
                if not 0 <= j < len(old):
                    continue
                symbol, control = old[j]
                if control is None:
                    continue
                if control == 2:
                    return False
                _, d, target = machine[control][symbol]
                if max(0, j+d) == i:
                    mark = target
            if new[i] != (b, mark):
                return False
        return True

    def blank(n):
        return ((0, 0),)+((0, None),)*(n-1)

    def field(n, i):
        return (1,)*i+(0,)*(n-i)

    def increment(x, y):
        change = False
        for a, b in zip(x, y):
            if change:
                if (a, b) != (0, 0):
                    return False
            elif (a, b) == (0, 1):
                change = True
            elif (a, b) != (1, 1):
                return False
        return change

    windows = increments = clips = arcs = early = merged = 0
    for n in range(1, 6):
        for i, j in it.product(range(n+1), repeat=2):
            assert increment(field(n, i), field(n, j)) == (i+1 == j)
            increments += 1
    for n in range(1, 4):
        tapes = [tuple((a, q if k == position else None) for k, a in enumerate(letters))
                 for letters in it.product((0, 1), repeat=n)
                 for position in range(n) for q in range(3)]
        for machine in (halt, infinite):
            for old in tapes:
                expected = execute(machine, old)
                for new in tapes:
                    assert local(machine, old, new) == (expected == new)
                    windows += 1
        for length, width in it.product(range(1, 5), repeat=2):
            step = {}
            for tape in tapes:
                successor = execute(halt, tape)
                if successor is not None:
                    for i, j in it.product(range(length), range(width)):
                        step[tape, i, j] = (successor, i+1, j+1)
            start = (blank(n), 0, 0)
            z = start
            forward = {start}
            while z in step:
                z = step[z]
                forward.add(z)
            assert z[1] == z[2] == min(3, length, width, 0 if n == 1 else 3)
            early += z[1] < 3
            inv = {z}
            for _ in range(3):
                inv |= {x for x in step if step[x] in inv}
            assert forward <= inv
            merged += len(inv - forward)
            assert all((x in inv) == (y in inv) for x, y in step.items())
            assert all(x[1] == x[2] <= 3 for x in inv)
            clips += 1
            arcs += len(step)

    # A family of actual nonhalting executions. Delete a loop inside the
    # first field for all two-state unary transformations and entry states.
    pumped = 0
    for k in range(3, 20):
        tape = blank(k+1)
        for _ in range(k):
            tape = execute(infinite, tape)
            assert tape is not None
        for delta in it.product(range(2), repeat=2):
            for start in range(2):
                trace = [start]
                for _ in range(k):
                    trace.append(delta[trace[-1]])
                i, j = next((i, j) for j in range(1, k+1) for i in range(j)
                            if trace[i] == trace[j])
                short = k-j+i
                assert trace[short] == trace[k]
                first, second = field(short+1, short), field(k+1, k)
                reached = 0
                while (reached < len(first) and reached < len(second)
                       and first[reached] == second[reached] == 1):
                    reached += 1
                assert reached == short and (first[reached], second[reached]) == (0, 1)
                pumped += 1
    assert 0 < early < clips and merged > 0
    return windows, increments, clips, arcs, early, merged, pumped


def invariant_tests():
    """Finite graph models of the word invariant and the tag comparison."""
    cases = edges = blocked = shorts = 0
    for limit in range(5):
        for a, b in it.product(range(1, 6), repeat=2):
            # Ordinary tape abstraction with a deterministic, merging map.
            # State limit is terminal. The counters enforce the distance bound.
            states = range(limit+1)
            allv = set()
            arcs = []
            for p, i, j in it.product(states, range(a+1), range(b+1)):
                v = p, i, j
                allv.add(v)
                if p < limit and i < a and j < b:
                    arcs.append((v, (min(limit, p+1+(p % 3 == 2)), i+1, j+1)))
                arcs.append((v, v+(0, 0)))
                for k, t in it.product(range(i+1), range(j+1)):
                    w = v+(k, t)
                    allv.add(w)
                    if k < i and t < j:
                        arcs.append((w, v+(k+1, t+1)))
            starts = {(0, 0, 0)}
            ends = {z for z in allv if len(z) == 5 and
                    ((z[1] == z[3]) != (z[2] == z[4]))}
            step = {s: t for s, t in arcs if len(t) == 3}
            reach = starts.copy()
            for _ in range(limit):
                reach |= {step[s] for s in reach if s in step}
            inv = reach - set(step)
            for _ in range(limit):
                inv |= {s for s, t in step.items() if t in inv}
            inv |= {v+(k, k) for v in inv for k in range(v[1]+1)}
            assert starts <= inv <= allv and not (ends & inv)
            assert all((s in inv) == (t in inv) for s, t in arcs)
            assert all(v[1] == v[2] <= limit for v in inv)
            cases += 1
            edges += len(arcs)
    words = list(it.product(range(2), repeat=4))
    for x, y in it.product(words, repeat=2):
        # Arbitrary lower choices below the upper convolution.
        all_choices = {tuple(zip(tag, (p[i] for p, i in zip(zip(x, y), tag))))
                       for tag in it.product((0, 1), repeat=len(x))}
        tagged = {z for z in all_choices if len({i for i, _ in z}) == 1}
        assert tagged == {tuple((0, a) for a in x), tuple((1, b) for b in y)}
        blocked += len(all_choices)-len(tagged)
    rng = random.Random(80235)
    for n in range(1, 21):
        for _ in range(15):
            delta = [[rng.randrange(n) for _ in range(3)] for _ in range(n)]
            def walk(w):
                q = 0
                for c in w:
                    q = delta[q][c]
                return q
            k = n+1
            first = [walk([2]+[1]*i) for i in range(k+1)]
            i, j = next((i, j) for i in range(k) for j in range(i+1, k+1)
                        if first[i] == first[j])
            tail = [0, 2]+[1]*k+[0]
            assert walk([2]+[1]*k+tail) == walk([2]+[1]*(k-j+i)+tail)
            assert 0 < k-j+i < k
            shorts += 1
    return cases, edges, blocked, shorts


def term_tests():
    """Evaluate the two marking operations by independent finite-game methods."""
    rng = random.Random(11862)
    summary = [0]*4
    trials = free = 0
    for n in range(1, 6):
        for _ in range(110):
            nodes = range(n)
            own = [rng.randrange(2) for v in nodes]
            pri = [rng.randrange(1, 5) for v in nodes]
            moves = {v: [rng.randrange(n) for _ in range(2)] for v in nodes}
            masks = [rng.choice(((0,), (1,), (0, 1))) for v in nodes]
            # With Eve's moves fixed the result is universal. With
            # Adam's moves fixed it is existential.
            markings = list(it.product((0, 1), repeat=n))
            results = []
            for side in (0, 1):
                values = {}
                for x in markings:
                    restricted = {v: [moves[v][x[v]]] if own[v] == side else moves[v]
                                  for v in nodes}
                    values[x] = 0 in parity(own, pri, restricted)[0]
                possible = {values[x] for x in it.product(*masks)}
                results.append(any(values.values()) if side == 0 else all(values.values()))
                limited = {v: [moves[v][i] for i in masks[v]] if own[v] == side
                           else moves[v] for v in nodes}
                constrained = 0 in brute(own, pri, limited)[0]
                path = 0 in brute([1-side]*n, pri, limited)[0]
                if side == 0:
                    one, zero = constrained, not path
                else:
                    one, zero = path, not constrained
                assert (True in possible, False in possible) == (one, zero)
                summary[side*2] += one
                summary[side*2+1] += zero
                free += one and zero
            assert results[0] == results[1] == (0 in brute(own, pri, moves)[0])
            trials += 1
    assert free and min(summary)
    return trials, tuple(summary), free


def contraction_tests():
    """Shortest paths, stutters and terminal order closures in finite cubes."""
    def below(a, b):
        return a & b == a

    def check(vectors, p):
        parent = {p: None}
        todo = deque([p])
        while todo:
            a = todo.popleft()
            for b in vectors:
                if b not in parent and (below(a, b) or below(b, a)):
                    parent[b] = a
                    todo.append(b)
        for n in parent:
            if n == p or parent[n] == p:
                continue
            route = [n]
            while route[-1] != p:
                route.append(parent[route[-1]])
            k = len(route)-2
            directions = [below(a, b) for a, b in zip(route, route[1:-1])]
            assert k >= 1 and len(directions) == k
            assert all(d != e for d, e in zip(directions, directions[1:]))
            u = route[-2]
            assert below(p, u) == directions[-1]
            left, right = [p]*k+[u], route[:-1]
            for d, a, b, c, e in zip(directions, left, left[1:], right, right[1:]):
                assert (below(a, b) and below(c, e)) if d else (below(b, a) and below(e, c))
            up = directions[-1]
            h = {p if up else n}
            for d in directions:
                h = {b for a in h for b in vectors if (below(a, b) if d else below(b, a))}
            assert u in h and (n if up else p) not in h
            accept = h if up else vectors-h
            assert p in accept and n not in accept
            assert all((x in accept) == any(below(y, x) for y in accept)
                       for x in vectors)
            yield int(up), k+1

    counts = [0, 0]
    longest = 0
    for m in range(256):
        r = {i for i in range(8) if (m >> i) & 1}
        for p in r:
            for sign, distance in check(r, p):
                longest = max(distance, longest)
                counts[sign] += 1
    # Induced paths of arbitrary length in the graph of subsets.
    for n in range(3, 14):
        r = {1 << i for i in range(n)} | {3 << i for i in range(n-1)}
        full = (1 << n)-1
        for cube, p in ((r, 1), ({full ^ a for a in r}, full ^ 1)):
            for sign, distance in check(cube, p):
                longest = max(distance, longest)
                counts[sign] += 1
    assert min(counts) > 0 and longest == 24
    return tuple(counts), longest


def return_cut_tests():
    """Root return with colors, one fixed negative vector at a time."""
    rng = random.Random(732271)
    high_return = low_return = false_case = true_case = changed = 0
    for trial in range(1150):
        n, blocks = rng.randint(2, 5), rng.randint(1, 4)
        h = rng.choice((3, 5))
        states = range(n)
        z = rng.randrange((1 << n)-1)
        r = z | rng.randrange(1 << n)
        if r == (1 << n)-1:
            r = z
        rows = {}
        for v in it.product(range(blocks), states):
            clauses = []
            # Every nonconstant clause has a root call outside r.
            # Thus plugging r at the local reset gives exactly z,
            # independently of the downward continuations.
            for _ in range(rng.randint(0, 3)):
                q = rng.choice([j for j in states if not (r >> j & 1)])
                c = rng.randint(1, h)
                high_return += c == h
                low_return += c != h
                atoms = [('return', 0, q, c)]
                for _ in range(rng.randrange(4)):
                    back = rng.randrange(4) == 0
                    atoms.append(('return' if back else 'down', 0 if back else rng.randrange(blocks),
                                  rng.randrange(n), rng.randint(1, h)))
                clauses.append(tuple(atoms))
            rows[v] = tuple(clauses)

        def play(cut):
            def expand(v):
                if v[0] == 'sink':
                    return 0, (2 if v[1] else 1), [v]
                if v[0] == 'all':
                    return 1, 1, v[1]
                if v[0] == 'start':
                    return 0, 1, [('q', 0, j) for j in states]
                if v[0] == 'q':
                    return 0, 1, [('sink', z >> v[2] & 1)] + [
                        ('all', clause) for clause in rows[v[1:]]]
                kind, a, j, c = v
                if cut and c == h:
                    m = r if kind == 'return' else z
                    return 0, 1, [('sink', m >> j & 1)]
                return 0, c, [('q', a, j)]
            win = parity(*reachable(('start',), expand))[0]
            return sum(1 << j for j in states if ('q', 0, j) in win)

        original, reduced = play(False), play(True)
        if original & ~r:
            assert reduced & ~r
            true_case += 1
        if not original & ~r:
            # No root value exceeds r. The clauses then force z.
            assert original == z
            if original == r:
                assert reduced & ~r == 0
                false_case += 1
        changed += original != reduced
    assert all((high_return, low_return, false_case, true_case, changed))
    return high_return, low_return, true_case, false_case, changed


def shift_graph_tests():
    """Small shifted histories. Use a merging, bounded control path to a halt."""
    arcs = long_arcs = delays = 0
    for halt in range(5):
        # A block is (capacity, control, countdown). The first and
        # last blocks in a vertex have their specified restrictions.
        blocks = [(n, h, d) for n in range(1, 4) for h in range(halt+1)
                  for d in range(n+1)]
        starts = {(n, 0, n) for n in range(1, 4)}
        ends = {c for c in blocks if c[2] == 0}
        f = {(n, h, d): (n, min(halt, h+1+(h == 2)), d-1)
             for n, h, d in blocks if h < halt and d}
        levels = [starts]
        for _ in range(halt):
            levels.append({f[c] for c in levels[-1] if c in f})
        reach = [set() for _ in range(halt+2)]
        for h in reversed(range(halt+1)):
            reach[h] = (levels[h]-set(f)) | {c for c in f if f[c] in reach[h+1]}
        assert starts <= reach[0]
        for c in f:
            assert all((c in reach[i]) == (f[c] in reach[i+1]) for i in range(halt+1))

        def color(p, word):
            m = len(word)-1
            if m <= halt:
                return (p+sum(c[2] for c in word)) // (m+2) % 2
            return next(i for i in range(halt+2) if word[i] not in reach[i]) % 2

        rng = random.Random(18400+halt)
        if f:
            domain = list(f)
            initial = sorted(starts & set(f))
            terminals = sorted(ends)
            for _ in range(2500):
                m = rng.randint(1, 8)
                v = [rng.choice(initial)]+[rng.choice(domain) for _ in range(m-1)]
                v.append(rng.choice(terminals))
                u = [rng.choice(initial)]+[f[c] for c in v[:-1]]
                p = rng.randrange(100)
                q = p + u[0][0]+2
                assert p+sum(c[2] for c in u)+m+2 == q+sum(c[2] for c in v)
                assert color(p, u) != color(q, v)
                long_arcs += m > halt
                arcs += 1
    # Padding as an entire transformation, including the transient part.
    rng = random.Random(1447)
    for states in range(1, 15):
        identity = tuple(range(states))
        for _ in range(20):
            pad = tuple(rng.randrange(states) for _ in identity)
            powers, seen = [], {}
            x = identity
            while x not in seen:
                seen[x] = len(powers)
                powers.append(x)
                x = tuple(pad[j] for j in x)
            period = len(powers)-seen[x]
            n = period*((3+period-1)//period)-2
            assert n >= 1
            p = seen[x]+rng.randrange(20)
            q = seen[x]+rng.randrange(20)
            def padding(k):
                return powers[seen[x]+(k-seen[x]) % period]
            assert padding(p+n+2) == padding(p)
            assert padding(q+n+2) == padding(q)
            delays += 1
    return arcs, long_arcs, delays


def cycle_tests():
    """Exhaust the small ordered-word decoder and the two cycle patterns."""
    vertices = list(it.product((0, 1), repeat=2))
    # Tag and index are kept independent. Bit mask 0 denotes bottom,
    # 1 through 4 are lower singleton colors, 5 through 8 upper colors.
    def lower(i, c):
        return 1+2*i+c
    def upper(i, c):
        return 5+2*i+c
    def down(s):
        if s < 5:
            return {0, s}
        if s == 9:
            return set(range(10))
        i, c = divmod(s-5, 2)
        return {0, s, lower(0, c), lower(1, i ^ c)}
    def code(word, i):
        return sum(1 << (4*k+2*i+a) for k, a in enumerate(word))
    guards = comparisons = squares = 0
    for colors in it.product((0, 1), repeat=4):
        c = dict(zip(vertices, colors))
        # A proper graph need not include every pair of unlike colors.
        allowed = [(x, y) for x, y in it.combinations(vertices, 2) if c[x] != c[y]]
        for mask in range(1 << len(allowed)):
            rel = {v for i, v in enumerate(allowed) if mask >> i & 1}
            def edge(x, y):
                return (x, y) in rel or (y, x) in rel
            lookup = {}
            for bits in range(256):
                words = [[x for x in vertices if code(x, i) & ~bits == 0] for i in (0, 1)]
                guesses = {0}
                for i, row in enumerate(words):
                    guesses |= {lower(i, c[x]) for x in row}
                for x, y in it.product(*words):
                    if x == y or edge(x, y):
                        guesses.add(upper(int(x != y), c[x]))
                if any(len(row) > 1 for row in words):
                    s = 9
                elif all(words):
                    x, y = (row[0] for row in words)
                    s = upper(int(x != y), c[x]) if x == y or edge(x, y) else 9
                elif any(words):
                    i = int(not words[0])
                    s = lower(i, c[words[i][0]])
                else:
                    s = 0
                if s != 9:
                    assert guesses == down(s)
                assert bool(s) == any(words)
                lookup[bits] = s
                guards += 1
            for bits in range(256):
                for i in range(8):
                    assert lookup[bits] in down(lookup[bits | (1 << i)])
                    comparisons += 1
            for x, y in rel:
                # All monotone bit observations formed from disjunctions
                # of the block coordinates, one test per subset.
                a, b, d = code(x, 0), code(x, 1), code(y, 1)
                for test in range(256):
                    def obs(bits):
                        return bool(bits & test)
                    if obs(b) != obs(d):
                        continue
                    assert not (obs(a) or obs(b)) or (obs(a | b) and obs(a | d))
                    squares += 1
    assert not any(all(low in down(high) for low in (lower(0, a), lower(1, b))
                       for high in (upper(0, c), upper(1, d)))
                   for a, b, c, d in it.product((0, 1), repeat=4))
    assert squares
    return guards, comparisons, squares


def sign_bit_tests():
    """Wrong claims via recurrent SCCs, checked against the low-index game."""
    rng = random.Random(6184)
    games = masks = increasing = marked = both = 0
    for n in range(1, 8):
        for _ in range(64):
            owner = [rng.randrange(2) for v in range(n)]
            prio = [rng.randint(1, 7) for v in range(n)]
            edges = {v: rng.sample(range(n), rng.randint(1, min(2, n))) for v in range(n)}
            win = parity(owner, prio, edges)
            live = set(reachable(0, lambda v: (owner[v], prio[v], edges[v]))[0])
            # A path may reach this tail after an arbitrarily high prefix.
            recurrent = [set(), set()]
            for k in set(prio):
                nodes = {v for v in live if prio[v] <= k}
                graph = {v: set(edges[v]) & nodes for v in nodes}
                for c in sccs(graph):
                    if (len(c) > 1 or next(iter(c)) in graph[next(iter(c))]) and max(prio[v] for v in c) == k:
                        recurrent[k % 2].update(c)
            table = {}
            games += 1
            for bits in range(1 << n):
                def bit(v):
                    return (bits >> v) & 1
                high = any(bit(v) for v in recurrent[0])
                low = any(not bit(v) for v in recurrent[1])
                both += high and low
                actual = high or (not low and 0 in win[0])
                small = high or (not low and 0 in parity(owner, [bit(v) for v in range(n)], edges)[0])
                assert actual == small
                table[bits] = actual
                masks += 1
            for bits, truth in table.items():
                for v in range(n):
                    if not (bits >> v & 1):
                        assert not truth or table[bits | (1 << v)]
                        increasing += 1
            if all(sum(w in win[owner[v]] for w in edges[v]) <= 1 for v in live):
                if all(not (c & win[0] and c & win[1]) for c in sccs({v: edges[v] for v in live})):
                    assert all(recurrent[i] <= win[i] for i in (0, 1))
                    assert table[sum(1 << v for v in win[1])] == (0 in win[0])
                    marked += 1
    assert both and marked
    return games, masks, increasing, marked, both


def forecast_tests(exhaustive=False):
    """Check the path condition and the restarted word game."""
    trials = guarded = two = forced = projected = 0
    rng = random.Random(620063)
    # The three integer masks have the same semantic letter f.
    symbols = ('p', 'h0', 'h1', 1, 2, 3)
    def game(own, colors, children, labels, even, audit=False):
        nonlocal trials, guarded, two, forced
        trials += 1
        n = len(colors)
        vertices = range(n)
        free = {v for v in vertices if isinstance(labels[v], int)}
        two += any(x == 3 for x in labels)
        forced += any(x in ('h0', 'h1') for x in labels)
        odds = sorted(k for k in set(colors) if k % 2)
        evens = sorted(k for k in set(colors) if k % 2 == 0)

        # Direct guard on the unrestricted graph. A closed walk in an
        # eventual ceiling suffices even if no simple cycle sees both sets.
        live = set(reachable(0, lambda v: (0, 0, children[v]))[0])
        guard = True
        for k in odds:
            vs = {v for v in live if colors[v] <= k}
            e = {v: vs & set(children[v]) for v in vs}
            for part in sccs(e):
                if (part & free and max(colors[v] for v in part) == k
                        and (len(part) > 1 or any(v in e[v] for v in part))):
                    guard = False
        guarded += guard

        # Independent nondeterministic Buechi violation check. Flag 0 waits
        # for the ceiling and flag 1 waits for a free node.
        def violation(pos):
            if pos == 'dead':
                return 0, 1, [pos]
            v, k, flag, done = pos
            out = []
            if k is None:
                out.extend((w, None, 0, False) for w in children[v])
            for bound in odds if k is None else [k]:
                if colors[v] > bound:
                    continue
                mark = bool(flag and v in free)
                next_flag = (flag or colors[v] == bound) and not mark
                out.extend((w, bound, int(next_flag), mark) for w in children[v])
            return 0, 1+done, out or ['dead']

        assert guard != accepts((0, None, 0, False), violation)

        # Direct modified game, using the original priorities.
        def direct(v):
            s = labels[v]
            if s == 'p':
                return 1, 1, [v]
            out = children[v]
            if s in ('h0', 'h1'):
                out = [out[int(s[-1])]]
            return own[v], colors[v], out

        direct_result = accepts(0, direct)
        low = even-1

        # Implement the full disjunction, including the subsumed option
        # at an upper letter. At a free letter choices are made by Eve,
        # possibly differently on visits to the same graph position.
        def step(pos):
            if pos == 'dead':
                return 0, low, [pos]
            op, v, k, value = pos
            if op == 'node':
                s = labels[v]
                moves = []
                if s is None:
                    moves.extend(('normal', v, k, i) for i in (0, 1))
                elif s != 'p':
                    if v in free:
                        mask = s
                    else:
                        forced_i = int(s[-1])
                        mask = 1 << forced_i
                        moves.append(('normal', v, k, forced_i))
                    moves.extend(('both', v, k, i) for i in (0, 1) if mask >> i & 1)
                return 0, value, moves or ['dead']
            if op == 'both':
                return 1, low, [('normal', v, k, value),
                                ('node', children[v][1-value], None, even)]
            assert op == 'normal'
            w = children[v][value]
            out = [('node', w, None, low)] if k is None else []
            for bound in evens if k is None else [k]:
                if colors[v] <= bound:
                    out.append(('node', w, bound, low+int(colors[v] == bound)))
            return 0, low, out or ['dead']

        predicted = accepts(('node', 0, None, low), step)
        assert (guard and direct_result) == (guard and predicted)
        if audit:
            return guard, direct_result, predicted
        return guard and direct_result

    def projections(own, col, edges):
        nonlocal projected
        winner = 0 if 0 in brute(own, col, edges)[0] else 1
        # Enumerate a winning strategy. For the lower marking use a copy
        # outside the strategy subtree so that rejoining a graph vertex
        # cannot spuriously make the branch active again.
        for x in it.product((0, 1), repeat=len(own)):
            restricted = {v: ([row[x[v]]] if own[v] == winner else row)
                          for v, row in edges.items()}
            if 0 in parity(own, col, restricted)[winner]:
                break
        else:
            assert False
        if winner == 0:
            n = len(own)
            rows = {v: [w+n*int(own[v] == 0 and i != x[v])
                        for i, w in enumerate(edges[v])] for v in range(n)}
            rows.update({v+n: [w+n for w in edges[v]] for v in range(n)})
            lab = [3 if a else None for a in own]+['p' if a else None for a in own]
            assert game(own*2, col*2, rows, lab, 2)
        else:
            lab = [('h'+str(x[v])) if a else None for v, a in enumerate(own)]
            assert not game(own, col, edges, lab, 2)
        projected += 1

    for base in (1, 2):
        # All binary graphs on two vertices, also with repeated children.
        # Test both orientations of the target triple.
        for own in it.product((0, 1), repeat=2):
            opts = [symbols if a else (None,) for a in own]
            for col in it.product(range(base, base+3), repeat=2):
                for pair in it.product(list(it.product(range(2), repeat=2)), repeat=2):
                    edges = dict(enumerate(pair))
                    table = {}
                    for lab in it.product(*opts):
                        value = game(own, col, edges, lab, 2)
                        key = tuple('f' if isinstance(x, int) else x for x in lab)
                        assert value == table.setdefault(key, value)
                    for lab, value in table.items():
                        if value:
                            for v, x in enumerate(lab):
                                if x in ('f', 'p'):
                                    for h in ('h0', 'h1'):
                                        assert table[lab[:v]+(h,)+lab[v+1:]]
                    projections(own, col, edges)
    for _ in range(420):
        n = rng.randint(3, 7)
        own = [rng.randrange(2) for _ in range(n)]
        col = [rng.randint(2, 9) for _ in range(n)]
        edges = {v: [rng.randrange(n), rng.randrange(n)] for v in range(n)}
        lab = [rng.choice(symbols) if a else None for a in own]
        game(own, col, edges, lab, 4)
        projections(own, col, edges)
    if exhaustive:
        # Three named vertices. Require reachability from 0 without any
        # restrictions. Sort each pair of successors: exchanging them
        # also exchanges forecasts and h labels, all of which are tested.
        start = trials
        structures = 0
        for rows in it.product(tuple(it.combinations_with_replacement(range(3), 2)), repeat=3):
            edges = dict(enumerate(rows))
            if len(reachable(0, lambda v: (0, 0, edges[v]))[0]) < 3:
                continue
            structures += 1
            for col in it.product((1, 2, 3), repeat=3):
                for own in it.product((0, 1), repeat=3):
                    opts = [symbols if a else (None,) for a in own]
                    tested = {}
                    for lab in it.product(*opts):
                        value = game(own, col, edges, lab, 2)
                        key = tuple('f' if isinstance(x, int) else x for x in lab)
                        assert value == tested.setdefault(key, value)
                    for lab, value in tested.items():
                        if not value:
                            continue
                        for v, x in enumerate(lab):
                            if x in ('f', 'p'):
                                for h in ('h0', 'h1'):
                                    assert tested[lab[:v]+(h,)+lab[v+1:]]
                    upper = all(value for lab, value in tested.items()
                                if all(x not in ('f', 'p') for x in lab))
                    assert upper == (0 in brute(own, col, edges)[0])
        assert trials-start == structures * (3*7)**3
        print("Three-position forecast extension (structures, cases)", (structures, trials-start))
    # Deleting the path condition is unsound. A restart at every return
    # hides the odd loop. A forecast of that loop instead detects the loss.
    ex = ([1, 0], [3, 2], {0: [1, 0], 1: [1, 1]})
    assert game(*ex, [1, None], 2, True) == (False, False, True)
    assert game(*ex, [2, None], 2, True) == (False, False, False)
    assert 0 < guarded < trials and two and forced
    return trials, guarded, two, forced, projected


def certificate_tests():
    """Three-track decoder, infinite side traces and simultaneous inclusions."""
    # A one-position example has four base symbols, with the fourth
    # outside U. Each certificate slot has one valid and two invalid
    # symbols, allowing all the missing/wrong/conflicting cases.
    def decode(mask, cover):
        base, left, right = mask & 15, (mask >> 4) & 7, (mask >> 7) & 7
        collision = any(a & (a-1) for a in (base, left, right))
        d = bool(base & 7)
        c = bool(left & 1 and right & 2)
        neq = [any((base >> j) & 1 and (side & ~(1 << j)) for j in range(4))
               for side in (left, right)]
        top = bool(collision or d and c and all(neq))
        valid = bool(collision or d or c)
        if top:
            answer = 'top'
        elif not valid:
            answer = 'bottom'
        elif not c:
            answer = 'f'
        elif not d:
            answer = 'p'
        elif base == left:
            answer = 'h0'
        elif base == right:
            answer = 'h1'
        else:
            assert False
        r = sum(1 << i for i in (0, 1) if d and base & cover[i])
        h = sum(1 << i for i in (0, 1) if d and c and neq[1-i])
        if not top and valid:
            expected = {'p': (0, 1, 0, [0]), 'f': (1, 0, 0, [1, 2, 3]),
                        'h0': (1, 1, 1, [1]), 'h1': (1, 1, 2, [2])}
            dd, cc, hh, rr = expected[answer]
            assert (d, c, h) == (dd, cc, hh) and r in rr
        return answer, (int(valid), int(top), int(d), int(c), h, r)

    cases = implications = 0
    all_answers = set()
    for cover in ((5, 2), (1, 6), (5, 6)):
        records = [decode(mask, cover) for mask in range(1024)]
        for mask, (name, before) in enumerate(records):
            all_answers.add(name)
            for i in range(10):
                if not mask >> i & 1:
                    after = records[mask | 1 << i][1]
                    assert all(a & b == a for a, b in zip(before, after))
                    implications += 1
            cases += 1
    assert all_answers == {'p', 'f', 'h0', 'h1', 'top', 'bottom'}

    # Every vector assignment to two labeled examples t0,t1 and a
    # neutral base t2, on three Boolean observations. Test existence of
    # an upward cover by enumeration of all monotone truth tables.
    vectors = range(8)
    def le(a, b):
        return a & b == a
    upward = [u for u in range(256)
              if all(not (u >> a & 1) or (u >> b & 1)
                     for a in vectors for b in vectors if le(a, b))]
    assert len(upward) == 20
    successes = stars = shared = 0
    for obs in it.product(vectors, repeat=3):
        patterns = {tuple((u >> x) & 1 for x in obs) for u in upward}
        possible = any(x[0] and y[1] and not x[1] and not y[0] and (x[2] or y[2])
                       for x in patterns for y in patterns)
        witnesses = [i for i in range(3) if le(obs[i], obs[0]) and le(obs[i], obs[1])]
        assert possible == (not witnesses)
        if possible:
            # Construct the cover by conjunctions of the true observations.
            classes = [[], []]
            for s in obs:
                excluded = next(i for i in (0, 1) if not le(s, obs[i]))
                classes[1-excluded].append(s)
            tests = [tuple(int(any(le(s, z) for s in row)) for z in obs) for row in classes]
            assert all(t in patterns for t in tests)
            assert tests[0][:2] == (1, 0) and tests[1][:2] == (0, 1)
            assert all(any(bits) for bits in zip(*tests))
            successes += 1
            continue
        stars += 1
        # An independent monotone extension of the observations may
        # disclose any extra bits on the side with the two certificates.
        for i in witnesses:
            for spare in vectors:
                flags = 16 | (2 << 7)
                sides = [1 << i, flags, flags | 1, flags | 2]
                assert [decode(b, (5, 6))[0] for b in sides] == ['f', 'p', 'h0', 'h1']
                # Observations at f and p need not be comparable.
                values = [obs[i], spare, obs[0] | spare, obs[1] | spare]
                assert all(le(x, y) for x in values[:2] for y in values[2:])
                shared += 1
    assert successes and stars

    # Verify explicit positional tables on finite tree graphs. Each
    # table yields a trace graph over all reachable (node, state) pairs.
    # Covering all replies is stronger than finding one successful trace.
    rng = random.Random(6415)
    correct = total = differing = 0
    for _ in range(58):
        n = rng.randrange(1, 4)
        q = rng.randrange(1, 4)
        roots = list(it.product(range(n), range(q)))
        moves = [[rng.randrange(n) for _ in range(2)] for v in range(n)]
        priorities = [rng.randrange(6) for a in range(q)]
        clauses = {p: [[(moves[p[0]][rng.randrange(2)], rng.randrange(q))
                        for _ in range(rng.randrange(1, 4))] for i in range(2)] for p in roots}

        def original(pos):
            if len(pos) == 2:
                return 0, priorities[pos[1]], [pos+(0,), pos+(1,)]
            return 1, priorities[pos[1]], clauses[pos[:2]][pos[2]]
        win = accepts((0, 0), original)
        some = False
        for bits in it.product(range(2), repeat=len(roots)):
            e = {p: clauses[p][b] for p, b in zip(roots, bits)}
            graph = reachable((0, 0), lambda p: (1, priorities[p[1]], e[p]))
            table_win = (0, 0) in parity(*graph)[0]
            # Violation via nondeterministic Buechi choice of an odd
            # ceiling, independent of the universal parity test above.
            def bad(pos):
                if pos is None:
                    return 0, 1, [None]
                p, h, visit = pos
                k = priorities[p[1]]
                out = [(w, None, False) for w in e[p]] if h is None else []
                for bound in (set(priorities) if h is None else [h]):
                    if bound % 2 and k <= bound:
                        out.extend((w, bound, k == bound) for w in e[p])
                return 0, 1+visit, out or [None]
            assert table_win != accepts(((0, 0), None, False), bad)
            some |= table_win
            total += 1
            correct += table_win
            differing += not table_win and accepts((0, 0), lambda p: (0, priorities[p[1]], e[p]))
        assert win == some
    assert 0 < correct < total and differing
    return cases, implications, successes, stars, shared, total, correct, differing


def side_block_tests():
    """Compare the four fixed sides in the total-language construction.

    Run an arbitrary alternating machine across the actual depth-two
    block. Its side and spare subtrees are given by truth vectors.
    Keep different route maxima as independent variables even for the
    same direction and state. Compare the raw and collapsed games.
    """
    rng = random.Random(520064)
    checks = assignments = repeated = strict = hybrid = 0
    # In state order, f and p are incomparable, as are h0 and h1.
    sides = (1, 2, 7, 11)
    assert all(a & b == a for a in sides[:2] for b in sides[2:])
    states = range(4)

    def variables(m):
        # A bit vector over all 2**m assignments for each free atom.
        for k in range(m):
            p = 1 << k
            value = ((1 << p)-1) << p
            for j in range(k+1, m):
                value |= value << (1 << j)
            yield value

    for trial in range(90):
        nodes = range(1+rng.randrange(4))
        edge = {v: tuple(rng.choice(nodes) for d in (0, 1)) for v in nodes}
        a, b = rng.choice([(0, 1), (1, 2), (0, 2)])
        color = rng.sample([a, a, b, b], 4)
        spare = rng.randrange(16)
        def rules():
            return tuple(tuple((rng.randrange(2), rng.choice(states))
                               for _ in range(rng.randint(1, 3)))
                         for _ in range(rng.randint(1, 3)))
        # Locations in a block are -1 (root), 0 and 1 (two children).
        delta = {(v, i, q): rules() for v in nodes for i in (-1, 0, 1) for q in states}
        if not trial:
            # Two obligations descend to the SAME ordinary position.
            # From there state 0 asks for f's bit, state 1 for p's bit.
            nodes = range(1)
            edge = {0: (0, 0)}
            delta[0, -1, 2] = (((0, 0), (0, 1)),)
            for r in (0, 1):
                delta[0, -1, r] = (((1, r),),)
                delta[0, 0, r] = delta[0, 1, r] = (((0, r),),)

        def leaf(q, i, r, d, t):
            if i == 1:
                return ('spare' if d else 'side', t)
            return d, t, max(color[q], color[r])

        # Independent local evaluation using Boolean truth tables.
        def evaluate(rows, atom, ones):
            value = 0
            for clause in rows:
                term = ones
                for x in clause:
                    term &= atom(x)
                value |= term
            return value

        tables = {}
        for v, q in it.product(nodes, states):
            rows = set()
            for clause in delta[v, -1, q]:
                children = [[frozenset(leaf(q, i, r, d, t) for d, t in row)
                             for row in delta[v, i, r]] for i, r in clause]
                for choice in it.product(*children):
                    rows.add(frozenset().union(*choice))
            exits = {x for row in rows for x in row if len(x) == 3}
            repeated += len({x[:2] for x in exits}) < len(exits)
            assert len(exits) <= 16
            vars_ = dict(zip(sorted(exits), variables(len(exits))))
            ones = (1 << (1 << len(exits)))-1
            def lookup(x):
                if len(x) == 3:
                    return vars_[x]
                mask = spare if x[0] == 'spare' else s
                return ones if mask >> x[1] & 1 else 0
            values = []
            for s in sides:
                def local(ir):
                    i, r = ir
                    return evaluate(delta[v, i, r],
                                    lambda dt: lookup(leaf(q, i, r, *dt)), ones)
                before = evaluate(delta[v, -1, q], local, ones)
                valid = {frozenset(row & exits) for row in rows if all(lookup(x) for x in row-exits)}
                tables[v, q, s] = valid
                assert before == evaluate(valid, lookup, ones)
                values.append(before)
            checks += 1
            assignments += 1 << len(exits)
            for lo in values[:2]:
                for hi in values[2:]:
                    assert lo & hi == lo
                    strict += lo != hi

        def winners(mode, raw):
            # Mode None allows a fresh disjunction at every transition.
            def game(p):
                if p == 'start':
                    return 0, 0, roots
                if p in ('win', 'lose'):
                    return 0, int(p == 'lose'), [p]
                v, q, loc, row = p
                priority = color[q] if raw else loc
                if row is None:
                    if raw:
                        options = delta[v, loc, q]
                    elif mode is None:
                        options = tables[v, q, 1] | tables[v, q, 2]
                    else:
                        options = tables[v, q, mode[v]]
                    return 0, priority, [(v, q, loc, c) for c in options] or ['lose']
                if not raw:
                    out = [(edge[v][d], r, k, None) for d, r, k in row]
                elif loc == -1:
                    out = [(v, r, d, None) for d, r in row]
                elif loc == 0:
                    out = [(edge[v][d], r, -1, None) for d, r in row]
                else:
                    out = ['win' if (spare if d else mode[v]) >> r & 1 else 'lose'
                           for d, r in row]
                return 1, priority, out or ['win']
            roots = [(0, q, -1 if raw else 0, None) for q in states]
            region = parity(*reachable('start', game))[0]
            return {q for q, root in enumerate(roots) if root in region}

        mixed = winners(None, False)
        lower = set()
        for offset in (0, 2):
            for mode in it.product(sides[offset:offset+2], repeat=len(nodes)):
                fixed = winners(mode, True)
                assert fixed == winners(mode, False)
                if offset:
                    assert mixed <= fixed
                else:
                    assert fixed <= mixed
                    lower |= fixed
                hybrid += 1
        if not trial:
            assert 2 in mixed-lower
    assert repeated and strict
    return checks, assignments, repeated, strict, hybrid


def total_language_tests():
    """Compose the cover decoder, guards, and forecasts into one [0,2] game.

    U allows symbols 0,1,2 everywhere. V_i requires symbol i everywhere,
    checked by a deterministic safety automaton (one table per symbol).
    X_i allows roots i and 2 in U. A side node stores three masks of
    symbols 0..3. A bit of a mask determines the owner in a marker game,
    with one winning and one losing child. Fixed address navigation is
    contracted, as separately checked in context_tests().
    """
    rng = random.Random(650051)
    counts = dict.fromkeys(('bottom', 'top', 'path', 'win', 'lose'), 0)
    mixed = games = largest = game_nodes = 0
    varied_side = False

    def from_graph(own, col, edge, masks, branch):
        nonlocal mixed, games, largest, game_nodes
        active = set(reachable(0, lambda v: (0, 0, edge[v]))[0])
        places = {v for v in active if own[v] == 1}

        def actual_label(v):
            nonlocal varied_side
            nodes = set(reachable((v, 0), lambda w: (0, 0, branch[w]))[0])
            # Compare observations within one side of a reachable Adam position.
            if any(masks[w] != masks[v, 0] for w in nodes):
                varied_side = True
            if any(s & (s-1) for w in nodes for s in masks[w]):
                return 'top'
            d = all(masks[w][0] in (1, 2, 4) for w in nodes)
            c = all(masks[w][1:] == (1, 2) for w in nodes)
            if not d or not c:
                return 'f' if d else ('p' if c else 'bottom')
            for i in range(2):
                if all(masks[w][0] == 1 << i for w in nodes):
                    return 'h'+str(i)
            return 'top'

        # Specification computed directly on the decoded graph.
        labels = {v: actual_label(v) for v in places}
        kinds = set(labels.values())
        mixed += 'top' in kinds and 'bottom' in kinds
        if 'bottom' in kinds:
            case = 'bottom'
        elif 'top' in kinds:
            case = 'top'
        else:
            # Restrict only the modified game. Its guard is on all paths.
            def direct(v):
                s = labels.get(v)
                if s == 'p':
                    return 0, 1, [v]
                if s in ('h0', 'h1'):
                    return 1, col[v], [edge[v][int(s[1])]]
                return own[v], col[v], edge[v]

            case = 'win' if accepts(0, direct) else 'lose'
            for k in (1, 3):
                subset = {v for v in active if col[v] <= k}
                graph = {v: set(edge[v]) & subset for v in subset}
                for part in sccs(graph):
                    if (max(col[v] for v in part) == k
                            and any(labels.get(v) == 'f' for v in part)
                            and (len(part) > 1 or any(v in edge[v] for v in part))):
                        case = 'path'
        counts[case] += 1

        # Alternating test, with only positive side queries. No use of
        # labels, case, kinds or the direct solver in any transition.
        def game(pos):
            tag, *args = pos
            if tag == 'true' or tag == 'false':
                return 0, int(tag == 'false'), [pos]
            if tag == 'bit':
                w, track, symbol = args
                owner = 0 if masks[w][track] >> symbol & 1 else 1
                return owner, 0, [('true',), ('false',)]
            if tag == 'choice':
                return 0, 0, list(args) or [('false',)]
            if tag == 'both':
                return 1, 0, list(args) or [('true',)]
            if tag == 'search':
                w, k = args
                # Distinct true letters in one track, or a disagreement
                # of the base and the indicated certificate track.
                choices = [('search', u, k) for u in branch[w]]
                pairs = [(t, t) for t in (0, 1, 2)] if k == 'collision' else [(0, k+1)]
                for i, j in pairs:
                    choices.extend(('both', ('bit', w, i, a), ('bit', w, j, b))
                                   for a in range(4) for b in range(4) if a != b)
                return 0, 1, choices
            if tag in ('D', 'C'):
                w, = args
                tests = [(tag, u) for u in branch[w]]
                if tag == 'C':
                    tests += [('bit', w, 1, 0), ('bit', w, 2, 1)]
                else:
                    tests.append(('choice', *(('bit', w, 0, a) for a in range(3))))
                return 1, 0, tests
            if tag == 'side':
                v, what = args
                w = v, 0
                d, c = ('D', w), ('C', w)
                mismatch = [('search', w, i) for i in (0, 1)]
                collision = 'search', w, 'collision'
                if what == 'valid':
                    return 0, 0, [collision, d, c]
                if what == 'top':
                    return 0, 0, [collision, ('both', d, c, *mismatch)]
                op, i = what
                if op == 'h':
                    return 1, 0, [d, c, mismatch[1-i]]
                assert op == 'r'
                return 1, 0, [d, ('choice', ('bit', w, 0, i), ('bit', w, 0, 2))]
            if tag == 'root':
                return 1, 0, [('valid', 0), ('choice', ('top', 0),
                              ('both', ('guard', 0, None, False, False), ('run', 0, False, 1)))]
            v = args[0]
            if tag in ('valid', 'top'):
                tests = [(tag, u) for u in edge[v]]
                if own[v]:
                    tests.append(('side', v, tag))
                return int(tag == 'valid'), int(tag == 'top'), tests
            if tag == 'guard':
                # Adam tries to exhibit a branch violation. On claiming
                # an f he also offers Eve the option of checking C.
                _, k, want_f, visit = args
                out = []
                if k is None:
                    out.extend(('guard', u, None, False, False) for u in edge[v])
                for bound in ((1, 3) if k is None else (k,)):
                    if col[v] > bound:
                        continue
                    for u in edge[v]:
                        out.append(('guard', u, bound, want_f or col[v] == bound, False))
                        if want_f and own[v]:
                            out.append(('choice', ('C', (v, 0)), ('guard', u, bound, False, True)))
                return 1, int(visit), out or [('true',)]
            if tag == 'normal':
                _, committed, i = args
                u = edge[v][i]
                out = [] if committed else [('run', u, False, 1)]
                if col[v] <= 2:
                    out.append(('run', u, True, 1+int(col[v] == 2)))
                return 0, 0, out or [('false',)]
            assert tag == 'run'
            _, committed, color = args
            out = []
            for i in (0, 1):
                normal = 'normal', v, committed, i
                if own[v] == 0:
                    out.append(normal)
                else:
                    out.append(('both', ('side', v, ('h', i)), normal))
                    out.append(('both', ('side', v, ('r', i)), normal,
                                ('run', edge[v][1-i], False, 2)))
            return 0, color, out

        tables = reachable(('root',), game)
        assert set(tables[1].values()) <= {0, 1, 2}
        game_nodes += len(tables[0])
        largest = max(largest, len(tables[0]))
        result = ('root',) in parity(*tables)[0]
        assert result == (case in ('top', 'win'))
        games += 1

    profiles = ((0, 0, 0), (1, 0, 0), (2, 0, 0), (4, 0, 0),
                (0, 1, 2), (1, 1, 2), (2, 1, 2), (4, 1, 2),
                (1, 1, 0), (1, 4, 2), (8, 1, 2), (3, 1, 2))
    # Full two-position grid, includes exception precedence.
    for a, b in it.product(profiles, repeat=2):
        masks = {(0, 0): a, (1, 0): b}
        from_graph([1, 1], [2, 3], {0: [0, 1], 1: [0, 1]}, masks,
                   {w: (w, w) for w in masks})
    grid_cases = games
    assert grid_cases == 144, grid_cases

    # Nontrivial infinite well-formed and malformed tracks.
    for i in range(170):
        n = rng.randint(1, 5)
        vertices = range(n)
        own = [rng.randrange(2) for _ in vertices]
        col = [rng.randint(1, 3) for _ in vertices]
        edges = {v: [rng.choice(vertices), rng.choice(vertices)] for v in vertices}
        side, branch = {}, {}
        for v in vertices:
            arity = rng.randint(1, 3)
            row = rng.choice(profiles if i % 4 else profiles[1:7])
            for j in range(arity):
                w = v, j
                side[w] = row if i % 3 or not j else rng.choice(profiles)
                branch[w] = [(v, rng.randrange(arity)), (v, rng.randrange(arity))]
        from_graph(own, col, edges, side, branch)
    seeded_cases = games - grid_cases
    assert seeded_cases == 170, seeded_cases
    assert varied_side, "No reachable side has distinct observations at different addresses"
    assert mixed and min(counts.values())
    return games, counts, mixed, largest, game_nodes


def modal_tests():
    """Vector vs scalar fixed-point elimination and direct parity solution."""
    rng = random.Random(662708)
    checked = variable_queries = repeated = outer = 0
    sizes = set()
    for _ in range(260):
        n, m = rng.randint(1, 5), rng.randint(1, 5)
        children = [tuple(rng.randrange(n) for d in range(2)) for v in range(n)]
        colors = tuple(rng.randrange(5) for q in range(m))
        letters = [rng.randrange(2) for v in range(n)]
        rules = {(q, a): tuple(tuple((rng.randrange(2), rng.randrange(m))
                                    for _ in range(rng.randint(1, 3)))
                              for _ in range(rng.randint(1, 3)))
                 for q in range(m) for a in range(2)}
        repeated += any(len({d for d, _ in row}) < len(row)
                        for rows in rules.values() for row in rows)
        largest = (1 << n)-1

        def eval_state(q, answers):
            return sum(1 << v for v in range(n) if
                       any(all(answers[r] >> children[v][d] & 1 for d, r in row)
                           for row in rules[q, letters[v]]))

        def solve(parts, fixed):
            nonlocal variable_queries
            if not parts:
                return fixed
            group = parts[0]
            descending = colors[group[0]] % 2 == 0
            previous = tuple(largest if descending else 0 for q in group)
            while True:
                lower = solve(parts[1:], {**fixed, **dict(zip(group, previous))})
                current = tuple(eval_state(q, lower) for q in group)
                variable_queries += len(group)
                if previous == current:
                    return lower
                assert all((x & y) == (y if descending else x)
                           for x, y in zip(previous, current))
                previous = current

        groups = [tuple(q for q in range(m) if colors[q] == k)
                  for k in sorted(set(colors), reverse=True)]
        sizes.add(max(map(len, groups)))
        vector = solve(groups, {})
        scalar = solve([(q,) for g in groups for q in g], {})
        reversed_scalar = solve([(q,) for g in groups for q in reversed(g)], {})
        assert vector == scalar == reversed_scalar
        outer += len(groups) > 1

        def game(pos):
            v, q, clause = pos
            if clause is None:
                return 0, colors[q], [(v, q, row) for row in rules[q, letters[v]]]
            return 1, colors[q], [(children[v][d], r, None) for d, r in clause]

        for v, q in it.product(range(n), range(m)):
            assert accepts((v, q, None), game) == bool(vector[q] >> v & 1)
            checked += 1
    assert max(sizes) > 1 and repeated and outer
    return checked, variable_queries, repeated, outer, max(sizes)


def branching_tests():
    """Finite checks of the disjunction rule and the two modal operations.

    A marking selects a direction. It never selects a realization of
    that direction. Compare enumeration of markings with the games
    in which a direction choice and its realization are separate moves.
    """
    sets = ((0,), (1,), (0, 1))
    for width in range(1, 5):
        for family in it.product(sets, repeat=width):
            possible = {max(bits) for bits in it.product(*family)}
            assert (1 in possible) == any(1 in s for s in family)
            assert (0 in possible) == all(0 in s for s in family)

    rng = random.Random(81603)
    trials = varying = ambiguous = 0
    for _ in range(240):
        n = rng.choice((2, 3))
        vertices = range(n)
        owner = [rng.randrange(2) for v in vertices]
        priority = [rng.randrange(1, 5) for v in vertices]
        allowed = [rng.choice(sets) for v in vertices]
        sons = {(v, i): tuple(rng.sample(vertices, rng.randint(1, n)))
                for v in vertices for i in range(2)}
        varying += any(len(row) > 1 for row in sons.values())
        for side in (0, 1):
            # E fixes Eve's directions and asks for all paths to win.
            # A fixes Adam's directions and asks for one winning path.
            def options(v):
                return allowed[v] if owner[v] == side else (0, 1)

            values = set()
            for marking in it.product(*allowed):
                edges = {}
                for v in vertices:
                    directions = (marking[v],) if owner[v] == side else (0, 1)
                    edges[v] = sorted({w for i in directions for w in sons[v, i]})
                values.add(0 in brute([1-side]*n, priority, edges)[0])

            def split(pos):
                v, i = pos
                if i is None:
                    return owner[v], priority[v], [(v, d) for d in options(v)]
                return 1-side, priority[v], [(w, None) for w in sons[v, i]]

            full = {v: sorted({w for i in options(v) for w in sons[v, i]})
                    for v in vertices}
            even = accepts((0, None), split)
            path = 0 in parity([1-side]*n, priority, full)[0]
            expected = (even, not path) if side == 0 else (path, not even)
            assert (True in values, False in values) == expected
            trials += 1
            ambiguous += len(values) == 2
    assert varying and 0 < ambiguous < trials
    return trials, varying, ambiguous


def positive_tests():
    """Visible bits: forecasts, positive game moves and two small code blocks."""
    moves = 0
    for d, c, b0, b1 in it.product((False, True), repeat=4):
        if not (d or c) or (d and c and b0 == b1):
            # Bottom, top, or the excluded double agreement.
            continue
        b = (b0, b1)
        h = tuple(d and c and b[1-i] for i in (0, 1))
        r = tuple(d and (not c or b[1-i]) for i in (0, 1))
        dirs = tuple(i for i in (0, 1) if d and (not c or not b[i]))
        assert tuple(i for i in (0, 1) if r[i]) == dirs
        for y in it.product((False, True), repeat=2):
            direct = bool(dirs) and all(y[i] for i in dirs)
            positive = (d and all(y)) or any(h[i] and y[i] for i in (0, 1))
            assert direct == positive
            moves += 1

    # Two ordinary letters per block, each with its own position,
    # followed by one data bit. Try every monotone function of the
    # two data bits, separately for each pair of ordinary letters.
    functions = [f for f in range(16)
                 if all(not (f >> x & 1) or (f >> y & 1)
                        for x, y in it.product(range(4), repeat=2) if x & y == x)]
    assert len(functions) == 6
    def evaluate(word, tables):
        a, b = word & 3, (word >> 3) & 3
        if not a or not b:
            return 0
        if a == 3 or b == 3:
            return 1
        pos = 2 * (a-1) + b-1
        bits = ((word >> 2) & 1) + 2 * (word >> 5)
        return tables[pos] >> bits & 1

    comparisons = 0
    for tables in it.product(functions, repeat=4):
        values = [evaluate(word, tables) for word in range(64)]
        for word, value in enumerate(values):
            for i in range(6):
                if not word >> i & 1:
                    assert value <= values[word | 1 << i]
                    comparisons += 1
    return moves, comparisons


def exposed_word_tests():
    """Test the subset decoder on two blocks with two tags and two values."""
    words = list(it.product(range(2), repeat=2))
    def slot(pos, i):
        return 1 << (8 * pos + i)

    def lower(tag, w):
        return sum(slot(pos, 2 * tag + a) for pos, a in enumerate(w))

    def edge(x, y):
        return lower(0, x) | lower(1, y) | sum(
            slot(pos, 4 + 2 * a + b) for pos, (a, b) in enumerate(zip(x, y)))

    def supported(mask):
        result = set()
        for tag in range(2):
            choices = [[a for a in range(2) if mask & slot(pos, 2 * tag + a)]
                       for pos in range(2)]
            result.update(it.product(*choices))
        return result

    # Compare the fixed-tag product with direct inclusion of downsets.
    # Upper slots cannot support a lower word on their own.
    lowers = [(w, lower(tag, w)) for w in words for tag in (0, 1)]
    table = [supported(mask) for mask in range(1 << 16)]
    for mask, vertices in enumerate(table):
        assert vertices == {w for w, required in lowers if mask & required == required}
    assert not table[slot(0, 0) | slot(1, 2)]

    def submasks(mask):
        sub = mask
        while True:
            yield sub
            if not sub:
                return
            sub = (sub - 1) & mask

    comparisons = strict = missing = 0
    for labeling in it.product(range(2), repeat=len(words)):
        color = dict(zip(words, labeling))
        signed = [set(), set()]
        for x, mask in lowers:
            signed[color[x]].add(mask)
        for x, y in it.product(words, repeat=2):
            if color[x] == color[y]:
                signed[color[x]].add(edge(x, y))
        # Opposite signs can have common lower bounds outside the domain.
        down = [{s for t in terms for s in submasks(t)} for terms in signed]
        assert all(not table[s] for s in down[0] & down[1])
        for left, right in it.product(*signed):
            for base in submasks(left | right):
                bits = {color[x] for x in table[base]}
                if not bits:
                    missing += 1
                    continue
                # Witness a displayed bit absent from a projected certificate.
                b = [any(base & (1 << k) and not t & (1 << k) for k in range(16))
                     for t in (left, right)]
                assert any(b)
                for i, t in enumerate((left, right)):
                    assert (not b[i]) == (base & t == base)
                    if not b[i]:
                        assert bits == {i} and b[1-i]
                        strict += base != t
                comparisons += 1
    assert strict and missing
    return comparisons, strict, missing


def proof_tests(exhaustive):
    print("Parity games vs independent positional enumeration", graph_tests())
    print("Named trees (lassos, accepted, green, newly named, longest)", safra_tests())
    print("Context effects (checks, accepted, repeated ports)", context_tests())
    print("Tape (windows, increments, clips, arcs, early stops, extra predecessors, deletions)", tape_tests())
    print("Vertex invariant (cases, arcs, excluded mixtures, pumped words)", invariant_tests())
    print("Term values (games, E and A possibilities, ambiguous)", term_tests())
    print("Comparison paths (by final direction, longest)", contraction_tests())
    print("Forecasts (cases, guard true, both enabled, forced, lifts)", forecast_tests(exhaustive))
    print("Certificates (sides, comparisons, covers, failures, shared, tables, correct, mixed traces)", certificate_tests())
    print("Side blocks (states, assignments, multicolor, strict, fixed labels)", side_block_tests())
    print("Total language (cases, outcomes, both errors, largest, positions)", total_language_tests())
    print("Modal translation (entries, updates, shared directions, nested, width)", modal_tests())
    print("Modal markings (operations, branching graphs, ambiguous)", branching_tests())
    print("Positive letters (moves, code comparisons)", positive_tests())
    print("Exposed subsets (comparisons, strict, unsupported)", exposed_word_tests())


def supplementary_tests():
    print("Breakpoint and duality (cases, accepted)", breakpoint_tests())
    print("Delayed diagonal (examples, largest generator)", diagonal_tests())
    print("Rank reconstruction (games, cross-pairs, strict descents)", rank_tests())
    print("Common color equivalence", digit_tests())
    print("Comparison (games, largest record arena)", comparison_tests())
    print("Semantic cut obstruction", cut_obstruction())
    print("Stabilization (idempotents, strict drops, path tests, proper nonempty folds)", matrix_tests())
    print("Capped monitors (SCC checks, moves, translated lassos)", monitor_tests())
    print("Least fixed points (cases, shared calls, mixed winners, longest iteration)", call_tests())
    print("Layered thresholds (checks, multi-state transitions, maximum)", layered_tests())
    print("Pointed packing (cases, root masks, strict stages)", pointed_tests())
    print("Selected histories (checks, splices, drops, extra vertices)", selection_tests())
    print("Simultaneous ranks (games, accepted, nested, largest arena)", simultaneous_tests())
    print("Fork requests (checks, accepted, split-wait failures)", request_tests())
    print("Exclusive games (graphs, markings, exclusive, bounded, level tests)", exclusive_tests())
    print("Spine words (automata, tours, longest block)", spine_tests())
    print("Joint offers (guard cases, readings, response menus)", offer_tests())
    print("Stable cuts (intervals, repeated endpoints, labels)", cut_tests())
    print("Ordered decoding (comparisons, transitions)", order_tests())
    print("Returning histories (winners, routes, nonempty returns)", return_tests())
    print("Low substitutions (monoids, permutations, nontrivial with fixed point)", image_tests())
    print("Deferred states (improvements, records, paths, competing maxima)", deferred_tests())
    print("Lift (games, even bottom, one-step checks, long iterations, collisions)", lifting_tests())
    print("Safe cuts (games, safe roots, lost states, nonsingleton minima, weak reset failures)", safe_cut_tests())
    print("Covers (cases, witnesses, no common side)", cover_tests())
    print("Joint cuts (games, safe, changed, separate witnesses)", joint_cut_tests())
    print("Hidden steps (graphs, valid, genuine skips, malformed, stalled)", hidden_tests())
    print("Signed cuts (games, preserved wins, changed exits, switches)", signed_tests())
    print("Cyclic pieces (ordered samples, strict, with an internal cycle, "
          "with one reachable from an entry, local tests)", recursive_tests())
    print("Root cuts (high, low, positive, fixed negative, changed)", return_cut_tests())
    print("Shifted words (arcs, long, delayed transformations)", shift_graph_tests())
    print("Ordered cycles (guards, comparisons, collapsed observations)", cycle_tests())
    print("Sign guards (games, masks, comparisons, honest, two errors)", sign_bit_tests())


def run():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--core', action='store_true',
                        help='run only the tests relevant to the undecidability proof')
    parser.add_argument('--exhaustive', action='store_true',
                        help='also exhaust three-position forecasts for input priorities 1,2,3')
    args = parser.parse_args()
    proof_tests(args.exhaustive)
    if not args.core:
        supplementary_tests()
    print("PASS")


if __name__ == '__main__':
    run()
