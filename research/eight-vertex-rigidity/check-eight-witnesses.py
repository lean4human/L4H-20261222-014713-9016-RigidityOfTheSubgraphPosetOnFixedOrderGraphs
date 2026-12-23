import csv
from itertools import combinations
from pathlib import Path


def read_rows(path):
    with Path(path).open(newline="") as f:
        for row in csv.reader(f, delimiter="\t"):
            yield tuple(map(int, row))


pairs = tuple(combinations(range(8), 2))
edge_idx = {edge: i for i, edge in enumerate(pairs)}
representatives = {}
decks = set()
for idx, mask, *deck in read_rows("eight-representatives.tsv"):
    assert idx == len(representatives) and 0 <= mask < 2**28
    assert len(deck) == 8 and all(0 <= card < 1044 for card in deck)
    representatives[idx] = mask
    decks.add(tuple(sorted(deck)))
assert len(representatives) == len(decks) == 12346

previous_base = -1
previous_index = -1
seen = set()
checked = 0
for idx, base, neighborhood, mask, canonical_idx, canonical, *p in read_rows("eight-extension-witnesses.tsv"):
    assert (idx, neighborhood) not in seen
    assert 0 <= idx < 1044 and 0 <= neighborhood < 128
    assert 0 <= base < 2**21
    if idx != previous_index:
        assert idx == previous_index + 1 and base > previous_base
        previous_index, previous_base = idx, base
    else:
        assert base == previous_base
    seen.add((idx, neighborhood))
    assert sorted(p) == list(range(8)) and canonical == representatives[canonical_idx]

    base_index = 0
    for current, (u, v) in enumerate(pairs):
        if v == 7:
            expected = (neighborhood >> u) & 1
        else:
            expected = (base >> base_index) & 1
            base_index += 1
        assert (mask >> current) & 1 == expected
        x, y = sorted((p[u], p[v]))
        assert (canonical >> edge_idx[x, y]) & 1 == expected
    checked += 1

assert checked == 1044 * 128 == len(seen)
print(f"Checked all {checked:,} distinct extensions and relabeling witnesses")
print(f"Found {len(decks):,} distinct recorded deletion decks for {len(representatives):,} representatives")
