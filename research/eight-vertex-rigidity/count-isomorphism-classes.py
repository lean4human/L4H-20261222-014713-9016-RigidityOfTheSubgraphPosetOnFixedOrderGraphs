from itertools import combinations, permutations
from math import factorial


def count_graphs(order):
    edges = tuple(combinations(range(order), 2))
    fixed = 0
    for vertex_permutation in permutations(range(order)):
        seen = set()
        edge_orbits = 0
        for edge in edges:
            if edge in seen:
                continue
            edge_orbits += 1
            while edge not in seen:
                seen.add(edge)
                x, y = (vertex_permutation[v] for v in edge)
                edge = (x, y) if x < y else (y, x)
        fixed += 2**edge_orbits
    classes, remainder = divmod(fixed, factorial(order))
    assert remainder == 0
    return classes


for n in (4, 5, 6, 7, 8):
    print(n, count_graphs(n))
