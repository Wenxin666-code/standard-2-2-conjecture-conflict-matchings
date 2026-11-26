"""Run the forest and host construction, then validate both colors on the original graph."""

from collections import Counter, defaultdict
from itertools import combinations, product

import networkx as nx


def edge(u, v):
    return tuple(sorted((u, v)))


def sums(graph, weights, offsets):
    total = {v: offsets.get(v, 0) for v in graph}
    for (u, v), w in weights.items():
        total[u] += w
        total[v] += w
    return total


def weightings(graph):
    edges = sorted(edge(u, v) for u, v in graph.edges)
    for choices in product((1, 2), repeat=len(edges)):
        yield dict(zip(edges, choices))


def proper(graph, offsets=None):
    for weights in weightings(graph):
        total = sums(graph, weights, offsets or {})
        if all(total[u] != total[v] for u, v in graph.edges):
            return weights
    return None


def assign_hosts(graph, x_set, interior, *, light_spokes=False):
    inside = graph.subgraph(interior)
    for weights in weightings(inside):
        base = sums(inside, weights, {})
        for choices in product((1, 2), repeat=len(interior)):
            points = dict(zip(sorted(interior), choices))
            total = {v: base[v] + points[v] for v in interior}
            if any(total[u] == total[v] for u, v in inside.edges):
                continue
            levels = defaultdict(list)
            for v in sorted(interior):
                levels[total[v]].append(v)
            for level in levels.values():
                neighbors = [sorted(x_set.intersection(graph[v])) for v in level]
                hosts = next(row for row in product(*neighbors) if len(set(row)) == len(row))
                for v, x in zip(level, hosts):
                    weight = points[v] - int(light_spokes)
                    if weight:
                        weights[edge(v, x)] = weight
            return weights
    raise AssertionError("No proper total weighting for the interior")


def repair_blue(blue, forest, hosts, stats):
    blocks = list(nx.connected_components(blue))
    index = {v: i for i, vs in enumerate(blocks) for v in vs}
    bad = {i for i, vs in enumerate(blocks) if proper(blue.subgraph(vs)) is None}
    auxiliary = nx.Graph()
    auxiliary.add_nodes_from(range(len(blocks)))
    for u, v in forest.edges:
        if index[u] != index[v]:
            auxiliary.add_edge(index[u], index[v], original=(u, v))
    for group in nx.connected_components(auxiliary):
        if bad.isdisjoint(group):
            continue
        if len(group) > 1:
            stats["auxiliary tree"] += 1
            for i, j in nx.bfs_edges(auxiliary, min(group)):
                u, v = auxiliary[i][j]["original"]
                forest.remove_edge(u, v)
                blue.add_edge(u, v)
        else:
            vs = blocks[next(iter(group))]
            block = blue.subgraph(vs)
            assert block.number_of_edges() > 1
            h = next(v for v in sorted(vs & hosts) if forest.degree[v] > 0
                     and block.degree[v] == 2 and any(block.degree[z] == 2 for z in block[v]))
            t = min(forest[h])
            assert t in vs
            forest.remove_edge(h, t)
            blue.add_edge(h, t)
            stats["single chord"] += 1
    weights = {}
    for vs in nx.connected_components(blue):
        local = proper(blue.subgraph(vs))
        assert local is not None
        weights.update(local)
    return weights


def check_interior_gap(graph, interior, residual, original_red, stats):
    """Use uniform interior weight 2 and independently choose all forest and spoke weights."""
    inside = graph.subgraph(interior)
    tree = residual.copy()
    tree.add_nodes_from(interior)
    tree.add_edges_from((u, v) for u, v in original_red if (u in interior) != (v in interior))
    assert nx.is_forest(tree)
    assert all(tree.degree[v] == 1 for v in interior)

    red = {edge(u, v): 2 for u, v in inside.edges}
    base = sums(graph, red, {})
    isolated_edges = set()
    for vs in nx.connected_components(tree):
        block = tree.subgraph(vs)
        weights = proper(block, base)
        if weights is None:
            assert len(vs) == 2 and all(base[v] == 0 for v in vs)
            isolated = edge(*vs)
            weights = {isolated: 1}
            isolated_edges.add(isolated)
        red.update(weights)
    final = sums(graph, red, {})
    defects = {e for e in red if final[e[0]] == final[e[1]]}
    tree_edges = {edge(u, v) for u, v in tree.edges}
    assert defects.intersection(tree_edges) == isolated_edges
    for u, v in inside.edges:
        if inside.degree[u] != inside.degree[v]:
            assert final[u] != final[v]
    if not isolated_edges and all(inside.degree[u] != inside.degree[v] for u, v in inside.edges):
        assert not defects
        stats["interior gap criterion"] += 1


def construct_labelling(graph, *, light_spokes=False):
    vertices = sorted(graph)
    x_set = set(next(t for n in range(len(graph), 0, -1)
                     for t in combinations(vertices, n) if graph.subgraph(t).number_of_edges() == 0))
    y_set = set()
    forest = nx.Graph()
    forest.add_nodes_from(x_set)
    for v in sorted(set(vertices) - x_set):
        if y_set.intersection(graph[v]):
            continue
        forest.add_node(v)
        forest.add_edges_from((x, v) for x in x_set.intersection(graph[v]))
        if nx.is_forest(forest):
            y_set.add(v)
        else:
            forest.remove_node(v)
    hosts = x_set | y_set
    interior = set(vertices) - hosts
    red = assign_hosts(graph, x_set, interior, light_spokes=light_spokes)
    blue = graph.copy()
    blue.remove_edges_from(red)
    blue.remove_edges_from(forest.edges)
    stats = Counter()
    for v in interior:
        assert any(forest.degree[h] for h in blue[v])
        if not y_set.intersection(graph[v]):
            stats["interior without Y neighbor"] += 1
    blue_weights = repair_blue(blue, forest, hosts, stats)
    assert nx.is_forest(forest)
    if not light_spokes:
        check_interior_gap(graph, interior, forest, red, stats)
    offsets = sums(graph, red, {})
    for vs in nx.connected_components(forest):
        block = forest.subgraph(vs)
        local = proper(block, offsets)
        if local is None:
            assert len(vs) == 2 and all(offsets[v] == 0 for v in vs)
            local = {edge(*vs): 1}
            stats["unloaded red K2"] += 1
        red.update(local)

    assert set(red).isdisjoint(blue_weights)
    assert set(red) | set(blue_weights) == {edge(u, v) for u, v in graph.edges}
    occupied = set()
    for weights, is_blue in [(red, False), (blue_weights, True)]:
        total = dict.fromkeys(graph, 0)
        for (u, v), weight in weights.items():
            assert weight in (1, 2)
            total[u] += weight
            total[v] += weight
        for u, v in weights:
            if total[u] == total[v]:
                assert not is_blue and u not in occupied and v not in occupied
                assert not light_spokes or weights[edge(u, v)] == 1
                occupied.update((u, v))
    stats["graphs with a red defect"] += bool(occupied)
    return red, blue_weights, stats


def construct(graph):
    return construct_labelling(graph)[2]


def main():
    atlas = [g for g in nx.graph_atlas_g() if len(g) >= 3 and nx.is_connected(g)]
    totals = Counter()
    for graph in atlas:
        totals.update(construct(graph))
    print(f"All {len(atlas)} connected atlas graphs of orders 3 through 7: {dict(totals)}.")

    # The maximum independent set is {0,1,2}; vertex 5 has no Y neighbor.
    # The blue C6 is an isolated auxiliary node and requires the same-shore chord.
    example = nx.Graph()
    example.add_edges_from((x, h) for x in (0, 1) for h in (3, 4, 5, 6))
    example.add_edges_from([(2, 5), (3, 4), (3, 6)])
    stats = construct(example)
    assert stats["single chord"] == 1 and stats["interior without Y neighbor"] == 1
    print(f"Isolated auxiliary C6 with an active X host: {dict(stats)}.")


if __name__ == "__main__":
    main()
