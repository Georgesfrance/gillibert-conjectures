"""Independent check of the symbolic band construction; not a Lean proof."""
from collections import Counter
from math import gcd
from pathlib import Path
import json


def edge(a, b):
    assert a != b
    return tuple(sorted((a, b)))


def check(n, k):
    assert n >= 3 and n % 2 == 1 and k * k % n == 1
    # The undirected inner edges permit replacing k by -k.
    if gcd(n, k - 1) == 1:
        k = (-k) % n
    r, s = gcd(n, k - 1), gcd(n, k + 1)
    assert r >= 3 and r * s == n and gcd(r, s) == 1
    outer = lambda i: i % n
    inner = lambda i: n + i % n
    graph = {edge(outer(i), outer(i + 1)) for i in range(n)}
    graph |= {edge(inner(i), inner(i + k)) for i in range(n)}
    spokes = {edge(outer(i), inner(i)) for i in range(n)}
    graph |= spokes
    factor = {edge(outer(i), inner(i)) for i in range(n) if i % r}
    factor |= {edge(outer(i), outer(i + 1)) for i in range(n) if i % r % 2 == 0}
    factor |= {edge(inner(i), inner(i + k)) for i in range(n) if i % r % 2 == 0}
    assert factor <= graph
    neighbors = {v: set() for v in range(2*n)}
    for a, b in factor:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert all(len(ns) == 2 for ns in neighbors.values())
    remaining, cycles = set(neighbors), []
    while remaining:
        todo = [next(iter(remaining))]
        component = set()
        while todo:
            v = todo.pop()
            if v in component:
                continue
            component.add(v)
            todo.extend(neighbors[v] - component)
        remaining -= component
        cycles.append(component)
    assert Counter(map(len, cycles)) == Counter([6*s] + [4*s]*((r-3)//2))
    cuts = {edge(outer(j), outer(j+1)) for j in range(0, r-2, 2)}
    joins = {edge(outer(j), outer(j+1)) for j in range(1, r-3, 2)}
    assert cuts <= factor and joins <= graph and not joins & factor
    assert all(sum(a in c and b in c for a, b in cuts) == 1 for c in cycles)
    path_edges = factor - cuts | joins
    assert len(path_edges) == 2*n - 1
    neighbors = {v: set() for v in range(2*n)}
    for a, b in path_edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert {v for v, ns in neighbors.items() if len(ns) == 1} == {0, r-2}
    previous, current, path = None, 0, []
    while True:
        assert current not in path
        path.append(current)
        following = neighbors[current] - ({previous} if previous is not None else set())
        if not following:
            break
        assert len(following) == 1
        previous, current = current, next(iter(following))
    assert len(path) == 2*n and len(set(path)) == 2*n
    h = len(path_edges & spokes)
    assert h == n-s and 3*h >= 2*n-1
    low_weight, high_weight = 3*h-2*n+1, 2*n-4
    assert low_weight > 0 and high_weight > 0
    assert 2*(low_weight + high_weight*h) == low_weight*(2*n-2) + high_weight*(2*n-1-h)
    return dict(n=n, k=k, r=r, s=s, cycle_lengths=sorted(map(len, cycles)),
                spokes=h, low_weight=low_weight, high_weight=high_weight,
                path=path)


if __name__ == '__main__':
    cases = [(3,1),(5,4),(9,8),(15,4),(15,11),(21,8),(35,6),
             (35,29),(45,19),(63,8),(77,34),(99,10),(143,12)]
    results = [check(n,k) for n,k in cases]
    out = dict(status='PASS', scope='Independent finite checks of one symbolic construction; not a Lean theorem or a census', cases=results)
    Path(__file__).with_name('odd-involution-gp-root-check.json').write_text(
        json.dumps(out, indent=2)+'\n', encoding='utf-8')
    print(json.dumps(dict(status='PASS', cases=len(results), lean=False)))
