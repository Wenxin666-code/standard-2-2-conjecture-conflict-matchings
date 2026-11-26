"""Check the global matching-recolouring criterion on the 994 connected atlas graphs.

For each graph, fix the first deterministic shifted-spoke construction. All edges
outside its red conflict matching remain fixed. Independently test every binary
weight assignment to the matching after moving all its edges to blue.
"""

from collections import Counter
from itertools import product

import networkx as nx

from check_red_matching import construct_labelling, sums


def constraints(vertices, red, blue):
    """Derive the retained-red, new-blue, and Boolean implication conditions."""
    red_sum = sums(vertices, red, {})
    blue_sum = sums(vertices, blue, {})
    matching = tuple(sorted(e for e in red if red_sum[e[0]] == red_sum[e[1]]))
    owner = {v: e for e in matching for v in e}
    assert len(owner) == 2 * len(matching) and all(red[e] == 1 for e in matching)
    assert all(blue_sum[u] != blue_sum[v] for u, v in blue)

    retained = {v: red_sum[v] - int(v in owner) for v in vertices}
    red_block = any(retained[u] == retained[v] for u, v in red.keys() - set(matching))
    endpoint_block = any(blue_sum[u] == blue_sum[v] for u, v in matching)
    forced_one, forced_two = set(), set()
    arcs = set()
    for x, y in blue:
        for u, v in ((x, y), (y, x)):
            if u not in owner:
                continue
            gap = blue_sum[v] - blue_sum[u]
            if v in owner:
                if gap == 1:
                    arcs.add((owner[u], owner[v]))
            elif gap == 1:
                forced_two.add(owner[u])
            elif gap == 2:
                forced_one.add(owner[u])

    closure = forced_two.copy()
    implications = nx.DiGraph()
    implications.add_nodes_from(matching)
    implications.add_edges_from(arcs)
    for e in forced_two:
        closure.update(nx.descendants(implications, e))
    return matching, red_block, endpoint_block, forced_one, forced_two, arcs, closure


def proper_after_flip(vertices, red, blue, assignment):
    """Rebuild both edge sets, then sum by incidence, without using constraints."""
    new_red = {e: w for e, w in red.items() if e not in assignment}
    new_blue = {**blue, **assignment}
    for weights in (new_red, new_blue):
        total = {v: sum(w for e, w in weights.items() if v in e) for v in vertices}
        if any(total[u] == total[v] for u, v in weights):
            return False
    return True


def check_graph(graph, totals, overlaps):
    red, blue, _ = construct_labelling(graph, light_spokes=True)
    matching, red_block, end_block, one, two, arcs, closure = constraints(graph, red, blue)
    force_block = not closure.isdisjoint(one)
    tests = (("retained red", red_block), ("new blue endpoints", end_block),
             ("forced weights", force_block))
    failures = tuple(name for name, blocked in tests if blocked)
    if failures:
        overlaps[failures] += 1
    totals["graphs"] += 1
    totals["matching edges"] += len(matching)
    totals["already proper"] += int(not matching)
    totals["repaired by moving matching"] += int(bool(matching) and not failures)
    totals["blocked for fixed labelling"] += int(bool(failures))
    for name, blocked in tests:
        totals[name] += int(blocked)
    totals["opposite forces at one edge"] += int(bool(one & two))
    totals["propagation necessary to block"] += int(force_block and one.isdisjoint(two))
    totals["with an implication between distinct matching edges"] += int(any(e != f for e, f in arcs))

    any_proper = False
    for choices in product((1, 2), repeat=len(matching)):
        assignment = dict(zip(matching, choices))
        by_constraints = (
            not red_block and not end_block
            and all(assignment[e] == 1 for e in one)
            and all(assignment[e] == 2 for e in two)
            and all(assignment[e] <= assignment[f] for e, f in arcs)
        )
        actual = proper_after_flip(graph, red, blue, assignment)
        assert actual == by_constraints, (matching, assignment)
        any_proper |= actual
        totals["assignments tested"] += 1
    assert any_proper == (not failures), (matching, failures)
    if not failures:
        witness = {e: 2 if e in closure else 1 for e in matching}
        assert proper_after_flip(graph, red, blue, witness)


def check_propagated_obstruction():
    # Red edges are isolated within red. The old blue edge 0--2 transmits
    # the forced weight 2 on (0,1) to (2,3), which is already forced to 1.
    vertices = range(9)
    red = {(0, 1): 1, (2, 3): 1}
    blue = {(0, 2): 1, (0, 4): 1, (2, 5): 2, (4, 6): 2, (5, 7): 1, (5, 8): 2}
    matching, red_block, endpoint_block, one, two, arcs, closure = constraints(vertices, red, blue)
    assert not red_block and not endpoint_block
    assert one == {(2, 3)} and two == {(0, 1)}
    assert arcs == {((0, 1), (2, 3))} and closure == set(matching)
    for weights in product((1, 2), repeat=2):
        assert not proper_after_flip(vertices, red, blue, dict(zip(matching, weights)))


def main():
    check_propagated_obstruction()
    totals, overlaps = Counter(), Counter()
    for graph in nx.graph_atlas_g():
        if len(graph) >= 3 and nx.is_connected(graph):
            check_graph(graph, totals, overlaps)
    expected = {
        "graphs": 994, "matching edges": 421, "already proper": 625,
        "repaired by moving matching": 55, "blocked for fixed labelling": 314,
        "retained red": 236, "new blue endpoints": 121, "forced weights": 63,
        "opposite forces at one edge": 63, "propagation necessary to block": 0,
        "with an implication between distinct matching edges": 10, "assignments tested": 1469,
    }
    assert dict(totals) == expected, dict(totals)
    assert dict(overlaps) == {
        ("retained red",): 166, ("new blue endpoints",): 52, ("forced weights",): 15,
        ("retained red", "new blue endpoints"): 33, ("retained red", "forced weights"): 12,
        ("new blue endpoints", "forced weights"): 11,
        ("retained red", "new blue endpoints", "forced weights"): 25,
    }, dict(overlaps)
    print("Connected atlas graphs of orders 3 through 7, one fixed labelling per graph.")
    for name, count in totals.items():
        print(f"{name}: {count}")
    print("Exact combinations of obstruction types (mutually exclusive):")
    for names, count in sorted(overlaps.items()):
        print(f"  {', '.join(names)}: {count}")


if __name__ == "__main__":
    main()
