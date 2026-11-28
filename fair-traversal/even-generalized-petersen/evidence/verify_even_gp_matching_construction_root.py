"""Independent replay of the symbolic even-GP construction, not a graph census."""
from collections import deque
from math import gcd
from pathlib import Path
import json

def edge(u, v):
    return tuple(sorted((u, v)))

def check(n, k):
    assert n >= 4 and n % 2 == 0 and k % 2 == 1
    m = n//2
    a, b = (k+1)//2, (1-k)//2
    assert a+b == 1
    d, h = gcd(m, a), m//gcd(m, a)
    labels = [(j*(b-a)+i*a) % m for j in range(d) for i in range(h)]
    assert sorted(labels) == list(range(m))
    assert all((y-x) % m in {a % m, b % m} for x, y in zip(labels, labels[1:]))
    # u_i=2i, v_i=2i+1. Each block contains two complete spokes.
    high = [v for j in labels for v in (4*j+1, 4*j, 4*j+2, 4*j+3)]
    M = {edge(2*i, 2*i+1) for i in range(n)}
    E = M | {edge(2*i, 2*((i+1) % n)) for i in range(n)}
    E |= {edge(2*i+1, 2*((i+k) % n)+1) for i in range(n)}
    assert sorted(high) == list(range(2*n))
    high_edges = {edge(u, v) for u, v in zip(high, high[1:])}
    assert high_edges <= E and M <= high_edges
    result = {'n': n, 'k': k, 'a': a, 'b': b, 'd': d, 'h': h,
              'directed_quotient_order': labels, 'actual_matching_saturated_hp': high,
              'matching_edges_used': n, 'high_path_verified': True}
    if (k*k) % n in (1, n-1):
        assert gcd(n, k) == 1
        low = [2*i for i in range(n)] + [2*((n-1+j*k) % n)+1 for j in range(n)]
        assert sorted(low) == list(range(2*n))
        low_edges = {edge(u, v) for u, v in zip(low, low[1:])}
        assert low_edges <= E and len(low_edges & M) == 1
        rotation = tuple(2*((i+1) % n)+layer for i in range(n) for layer in range(2))
        swap = tuple(2*((k*i) % n)+(1-layer) for i in range(n) for layer in range(2))
        for g in (rotation, swap):
            assert sorted(g) == list(range(2*n))
            assert {edge(g[u], g[v]) for u, v in E} == E
        identity = tuple(range(2*n))
        group, seen = [identity], {identity}
        for g in group:
            for s in (rotation, swap):
                composed = tuple(s[g[x]] for x in range(2*n))
                if composed not in seen:
                    seen.add(composed)
                    group.append(composed)
        assert {g[0] for g in group} == set(range(2*n))
        assert {edge(g[0], g[1]) for g in group} == M
        assert {edge(g[0], g[2]) for g in group} == E-M
        low_weight, high_weight = n+1, 2*n-4
        coverage = {e: 0 for e in E}
        for g in group:
            for path, weight in ((low, low_weight), (high, high_weight)):
                translated = [g[x] for x in path]
                for u, v in zip(translated, translated[1:]):
                    coverage[edge(u, v)] += weight
        assert len(set(coverage.values())) == 1
        K = next(iter(coverage.values()))
        R = len(group)*(low_weight+high_weight)
        assert len(E) == 3*n and K*len(E) == R*(2*n-1)
        result['ordinary_fair_certificate'] = {
            'actual_low_path': low, 'group_order': len(group),
            'verified_vertex_transitive': True, 'actual_edge_orbits': [n, 2*n],
            'low_weight': low_weight, 'high_weight': high_weight,
            'family_size': R, 'common_edge_coverage': K,
            'every_actual_edge_counted': True}
    return result

parameters = [(4, 1), (6, 5), (12, 5), (14, 3), (18, 3), (24, 5), (34, 13), (70, 29)]
results = [check(n, k) for n, k in parameters]
report = {'status': 'PASS', 'construction_boundary_cases': results,
          'scope': 'Independent finite replays of a general ordinary construction; no Lean theorem or full Fair resolution.',
          'includes_zero_generator_nonunit_generators_non_coprime_k': True,
          'ordinary_fair_scope': 'n even, k odd, k^2=+1 or -1 modulo n; other cases only assert the constructed matching-saturated HP.'}
Path(__file__).with_name('EVEN-GP-MATCHING-CONSTRUCTION-ROOT-CHECK.json').write_text(json.dumps(report, indent=2))
print(json.dumps({'status': 'PASS', 'construction_cases': len(results),
                  'fair_certificates': [{'n': r['n'], 'k': r['k'],
                                        'r': r['ordinary_fair_certificate']['family_size'],
                                        'coverage': r['ordinary_fair_certificate']['common_edge_coverage']}
                                       for r in results if 'ordinary_fair_certificate' in r]}))
