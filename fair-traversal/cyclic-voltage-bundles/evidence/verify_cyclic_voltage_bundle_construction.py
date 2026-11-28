"""Exercise the actual LOW/HIGH construction, not just its scalar formulas.
These are boundary checks of an ordinary proof, not a new graph census or Lean.
"""
from itertools import combinations, permutations
from pathlib import Path
import json

def edge(a, b):
    return tuple(sorted((a, b)))

def cycle_family(n):
    # Cut each edge of a fixed cycle; retain actual oriented vertex lists.
    return [[(start+j) % n for j in range(n)] for start in range(n)]

bases = [('K2', 2, {(0, 1)}, [[0, 1]]),
         ('C3', 3, {edge(i, (i+1) % 3) for i in range(3)}, cycle_family(3)),
         ('C4', 4, {edge(i, (i+1) % 4) for i in range(4)}, cycle_family(4)),
         ('K4', 4, set(combinations(range(4), 2)), list(map(list, permutations(range(4)))))]
reports = []
for name, n, base_edges, paths in bases:
    degrees = [sum(v in e for e in base_edges) for v in range(n)]
    assert len(set(degrees)) == 1
    delta = degrees[0]
    base_counts = {e: 0 for e in base_edges}
    for path in paths:
        assert sorted(path) == list(range(n))
        for u, v in zip(path, path[1:]):
            base_counts[edge(u, v)] += 1
    assert len(set(base_counts.values())) == 1
    r, k = len(paths), next(iter(base_counts.values()))
    t = 2*r-delta*k
    for p in (3, 4, 5):
        marked = max(base_edges)
        def voltage(u, v):
            return (1 if u < v else -1) if edge(u, v) == marked else 0
        vertices = {(v, j) for v in range(n) for j in range(p)}
        vertical = {edge((v, j), (v, (j+1) % p)) for v, j in vertices}
        external = {edge((u, j), (v, (j+voltage(u, v)) % p))
                    for u, v in base_edges for j in range(p)}
        assert not vertical & external
        actual_edges = vertical | external
        low_count = {e: 0 for e in actual_edges}
        high_count = {e: 0 for e in actual_edges}
        def count_translates(path, counts):
            assert len(path) == n*p and set(path) == vertices
            for shift in range(p):
                translated = [(v, (j+shift) % p) for v, j in path]
                for u, v in zip(translated, translated[1:]):
                    counts[edge(u, v)] += 1  # Missing key rejects a fake step.
        for seed in paths:
            for path in (seed, seed[::-1]):
                low, entry = [], 0
                for j, u in enumerate(path):
                    low.extend((u, (entry+s) % p) for s in range(p))
                    if j+1 < n:
                        entry = (entry+p-1+voltage(u, path[j+1])) % p
                phases = [0]
                for u, v in zip(path, path[1:]):
                    phases.append((phases[-1]+voltage(u, v)) % p)
                high = []
                for sheet in range(p):
                    order = range(n) if sheet % 2 == 0 else range(n-1, -1, -1)
                    high.extend((path[j], (phases[j]+sheet) % p) for j in order)
                count_translates(low, low_count)
                count_translates(high, high_count)
        assert {low_count[e] for e in external} == {2*k}
        assert {low_count[e] for e in vertical} == {2*r*(p-1)}
        assert {high_count[e] for e in external} == {2*p*k}
        assert {high_count[e] for e in vertical} == {(p-1)*t}
        A, B = 2*r*(p-1)-2*k, 2*p*k-(p-1)*t
        assert A > 0 and B > 0
        mixed = {B*low_count[e]+A*high_count[e] for e in actual_edges}
        assert len(mixed) == 1
        R, K = 2*p*r*(A+B), mixed.pop()
        assert K*len(actual_edges) == R*(n*p-1)
        reports.append({'base': name, 'p': p, 'vertices': n*p,
                        'A': A, 'B': B, 'r': R, 'k': K,
                        'all_actual_paths_and_edges_checked': True})
result = {'status': 'PASS', 'boundary_cases': reports,
          'scope': 'Generic-construction checks, not a formal Lean theorem or full Fair resolution.'}
target = Path(__file__).with_name('CYCLIC-VOLTAGE-BUNDLE-CONSTRUCTION-CHECK.json')
target.write_text(json.dumps(result, indent=2))
print(json.dumps({'status': 'PASS', 'cases': len(reports),
                  'includes_even_and_odd_fibres': True, 'includes_degree_one_base': True}))
