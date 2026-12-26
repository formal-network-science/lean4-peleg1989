# The results the paper cites

One directory for each source, `Peleg1989/External/<Source>/`, with declarations in the namespace
`External.<Source>` and a README that gives the source, the statement, how the paper uses it,
and the argument that proves it here. The modules import Mathlib, [`Peleg1989/Basic/`](../Basic), the definitions
of [`Peleg1989/Defs.lean`](../Defs.lean) and the libraries that this repository requires, never the paper's sections.

| Source | Paper | Result | Theorem |
| --- | --- | --- | --- |
| [`Awerbuch1985`](Awerbuch1985) | Lemma 2.3 | partitions into clusters of radius `log_k n` with few pairs of neighboring clusters | `exists_partition` |
| [`Bollobas1978`](Bollobas1978) | Lemma 2.7 | graphs of girth `r` with `¼ n^{1 + 1/r}` edges | `exists_girth_ge` |
| [`GareyJohnson1979`](GareyJohnson1979) | proof of Theorem 2.2 | Edge Dominating Set for bipartite graphs is NP-complete | `edgeDominatingSet_npComplete` |
| [`Gavril1974`](Gavril1974) | Theorem 3.8 | the chordal graphs are the graphs with a clique tree | `isChordal_iff_exists_isCliqueTree`, `exists_mem_maxClique_iff` |
| [`Gilbert1984`](Gilbert1984) | Theorem 3.4 | a maximal clique separates a chordal graph into components of at most half the size | `exists_separating_clique` |
| [`Golumbic1980`](Golumbic1980) | pp. 104, 105 | split graphs are chordal; a chordal graph has at most `n` maximal cliques | [`External.Golumbic1980.isChordal_of_isSplit`](Golumbic1980/Chordal.lean#L23), `card_maxClique_le` |
| [`PelegUllman1987`](PelegUllman1987) | Lemma 2.10 | 3-spanners of the hypercubes with fewer than `7 · 2^d` edges | `exists_spanner_cube` |

The statements are those of the paper. Where a source was not consulted, its directory says so, and
the proof is named by its argument, without a claim that the source argues in the same way.
