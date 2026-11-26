# Theorem-to-Lean index

The [English](main.pdf) and [Chinese](main-zh.pdf) editions use the same numbering. All declarations below are under the `Formal22` namespace.

| Paper | Lean declaration | What the proof checks |
| --- | --- | --- |
| Theorem 1.1 | [`Principal.lightRedMatching_of_classification`](Formal22/MainResults.lean#L77) | For every finite simple graph, all blue edges are proper and the red conflicts form a matching of weight-one edges. Uses the classification specified below. |
| Lemma 2.1 | [`TreeGraph.oneShoreTree`](Formal22/TreeWeights.lean#L154) and [`TreeGraph.singleEdge_iff`](Formal22/TreeWeights.lean#L181) | Proper tree weightings with arbitrary nonnegative integer offsets on one side. Includes the exact one-edge exception. |
| Lemma 2.2 | [`Principal.blueLaw_of_structure`](Formal22/MainResults.lean#L43) with [`OddCactus.structure_of_classification`](Formal22/OddCactus.lean#L192) | Adds a subset of the available edges and constructs a proper blue weighting. Uses the same classification as Theorem 1.1. |
| Proposition 2.3 | [`InteriorGap.fixedInterior`](Formal22/InteriorGap.lean#L53) and [`InteriorGap.standard_of_gap`](Formal22/InteriorGap.lean#L172) | Given the decomposition and proper blue weighting in the statement, confines forest conflicts to isolated red edges and proves the sufficient internal-gap condition. |
| Proposition 2.4 | [`GlobalRecolour.repair_iff`](Formal22/GlobalRecolour.lean#L310) | Checks both directions of the criterion for changing the original matching alone, using weights and sums on the original graph. |

## External input and verification scope

The [classification premise](Formal22/OddCactus.lean#L184) states that a connected bipartite graph without a proper 1,2-edge weighting is an odd multi-cactus, specialized here to simple graphs. It appears as an argument of the main Lean theorem. Its consequences for the blue repair are proved in the repository. The Deng–Qiu total-weighting result in the unit-increment case used in the paper is [proved in Lean](Formal22/MainResults.lean#L66). [Thomassen–Wu–Zhang, Theorem 5.1](https://backend.orbit.dtu.dk/ws/portalfiles/portal/128144673/CQ_2_postscript.pdf#page=14) · [Deng–Qiu, proof version](https://arxiv.org/html/2506.14253v8)

`lake build` imports the [axiom audit](Formal22/Audit.lean), which permits `propext`, `Classical.choice` and `Quot.sound`. Inspect the theorem type to see its mathematical hypotheses. These Lean commands can be used in a file at the repository root:

```lean
import Formal22
#check Formal22.Principal.lightRedMatching_of_classification
#print axioms Formal22.Principal.lightRedMatching_of_classification
#check Formal22.GlobalRecolour.repair_iff
#print axioms Formal22.GlobalRecolour.repair_iff
```

The linear running-time bound following Proposition 2.4 is justified by the adjacency-list argument in the paper. The finite counts are reproduced by the [Python check](verification/check_light_recolour.py). The Lean statement of Proposition 2.4 establishes the mathematical equivalence.

## Literature checked

- Baudon, Bensmail and Vayssieres prove a forest bound and ask about red conflict graphs of maximum degree one. This is the question addressed by Theorem 1.1. [Paper, p. 135](https://www.opuscula.agh.edu.pl/vol46/2/art/opuscula_math_4606.pdf#page=9)
- For Lemma 2.1, the zero-offset tree case is already known. The paper allows independent offsets on one side. [Khatirinejad et al., Corollary 2.7](https://dmtcs.episciences.org/articles/570/download#page=5) · [Madarasi on two tree-edge weights](https://arxiv.org/abs/2608.08438)
- The comparison also included publicly searchable preprints and GitHub records, including a [catalogue of questions](https://github.com/10m-u/open-problems-catalog/blob/ca8d4d44ba3db527f19f28928c240168f545ecfe/problems/mathematics/combinatorics-graph-theory-part-3.md) and [code for tree weightings](https://github.com/madarasip/ab-edge-weighting-tree). This records the scope of the search as of November 26, 2026.
