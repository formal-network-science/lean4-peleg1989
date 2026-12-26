# Peleg and Schäffer 1989, in Lean

[![Lean Action CI](https://github.com/formal-network-science/lean4-peleg1989/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-peleg1989/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of David Peleg and Alejandro A. Schäffer (1989), "Graph spanners", Journal of Graph Theory 13,
99–116, <https://doi.org/10.1002/jgt.3190130114>. It belongs to the hub
[lean4-netsci-reduction](https://github.com/formal-network-science/lean4-netsci-reduction) (Network reduction), in the
collection rooted at [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A `t`-spanner of a graph is a subgraph with the same vertices in which every distance is at most `t` times as long as in
the graph. The paper asks how few edges a spanner can have. It gives upper and lower bounds for general graphs, for
chordal graphs (those without induced cycles of length greater than 3) and for directed graphs, and proves that deciding
whether a graph has a `t`-spanner with at most `m` edges is NP-complete.

Every mathematical claim of the paper is formalized and proved, a few in a corrected form, and so is every result that its
proofs cite. NP-completeness and polynomial time are theorems about Turing machines. The paper's results stand; Lemma 4.1
needs graphs with at least two vertices.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Section 2, pp. 100–103: Lemma 2.1, Theorem 2.2 (NP-completeness), Figures 1 to 3 | proved |
| Section 2, pp. 102–103: partitions, Theorem 2.4, Corollaries 2.5 and 2.6, with polynomial-time algorithms | proved |
| Section 2, p. 104: Lemmas 2.7 and 2.8, Theorem 2.9, classes of graphs with sparse spanners, Lemma 2.10 on hypercubes | proved |
| Section 3, pp. 104–107: star spanners, Theorem 3.2, Lemma 3.3 (2-spanners of chordal graphs) | proved |
| Section 3, pp. 107–108: Lemmas 3.5 and 3.6, Theorem 3.7 (3-spanners) | proved |
| Section 3, pp. 108–114: Theorem 3.8, Lemmas 3.9 to 3.17, Theorem 3.18 (5-spanners), with a polynomial-time algorithm, and the Example | proved |
| Section 4, pp. 114–115: directed graphs, NP-completeness, Lemma 4.1, Theorem 4.2 | proved; Lemma 4.1 for `n ≥ 2` (E19), Theorem 4.2 for strongly connected graphs (E21) |
| Cited results: partitions into clusters, dense graphs of large girth, edge dominating sets, spanners of hypercubes, separators and clique trees of chordal graphs | proved |

## Main results

`n` is the number of vertices. All of these are in the Challenge, [`Challenge.lean`](palomar/Peleg1989/Challenge.lean).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 2.2 | [`theorem2_2`](Peleg1989/Section2/NPComplete.lean#L233), [`theorem2_2_two`](Peleg1989/Section2/NPComplete.lean#L238) | whether a graph has a `t`-spanner with at most `m` edges is NP-complete, also for `t = 2` |
| Theorem 2.4 | [`theorem2_4`](Peleg1989/Section2/UpperBound.lean#L154), [`theorem2_4_polyTime`](Peleg1989/Section2/Algorithm.lean#L69) | for `1 < k < n`, a `(4 log_k n + 1)`-spanner with at most `k n` edges, in polynomial time for rational `k` |
| Corollary 2.5 | [`corollary2_5`](Peleg1989/Section2/UpperBound.lean#L165), [`corollary2_5_polyTime`](Peleg1989/Section2/Algorithm.lean#L86) | an `O(log n)`-spanner with at most `2n` edges, in polynomial time |
| Corollary 2.6 | [`corollary2_6`](Peleg1989/Section2/UpperBound.lean#L175), [`corollary2_6_polyTime`](Peleg1989/Section2/Algorithm.lean#L104) | for `r ≥ 1`, a `(4r + 1)`-spanner with at most `n^{1 + 1/r}` edges, in polynomial time |
| Theorem 2.9 | [`theorem2_9`](Peleg1989/Section2/LowerBound.lean#L52) | for `r ≥ 3` and every large `n`, a graph whose `(r - 2)`-spanners have at least `¼ n^{1 + 1/r}` edges |
| Lemma 2.10 | [`lemma2_10`](Peleg1989/Section2/Families.lean#L283) | a 3-spanner of the `d`-dimensional cube with fewer than `7 · 2^d` edges |
| Theorem 3.2 | [`theorem3_2`](Peleg1989/Section3/StarSpanner.lean#L290) | a 2-spanner of a chordal graph with at most `2 n^{1.5}` edges |
| Lemma 3.3 | [`lemma3_3`](Peleg1989/Section3/SplitGraph.lean#L235) | for every large `n`, a split graph whose 2-spanners have `Ω(n^{1.5})` edges |
| Theorem 3.7 | [`theorem3_7`](Peleg1989/Section3/Separation.lean#L450) | a 3-spanner of a chordal graph with at most `n + n log₂ n` edges |
| Theorem 3.18 | [`theorem3_18`](Peleg1989/Section3/FiveSpanner.lean#L381), [`theorem3_18_polyTime`](Peleg1989/Section3/Algorithm.lean#L18) | a 5-spanner of a chordal graph with at most `2n - 2` edges, in polynomial time |
| Section 4 | [`directed_npComplete`](Peleg1989/Section4/NPComplete.lean#L195) | Theorem 2.2 for directed graphs |
| Lemma 4.1 | [`lemma4_1`](Peleg1989/Section4/LowerBound.lean#L322), [`lemma4_1_printed`](Peleg1989/Section4/LowerBound.lean#L335) | for `n ≥ t` and `n ≥ 2`, a directed graph with at least `n²/(2t²)` edges whose only `t`-spanner is itself, and bounds on its edge-connectivity |
| Theorem 4.2 | [`theorem4_2`](Peleg1989/Section4/LowerBound.lean#L394) | strongly connected directed graphs whose `t`-spanners have at least `n²/(2t²)` edges |

Every claim of the paper with its Lean name and its dependencies is in [`REPORT.md`](docs/Peleg1989/REPORT.md),
Section 8.

## What the audit found

| | Finding |
| --- | --- |
| E19 | Lemma 4.1 claims an edge-connectivity that its proof never mentions. It is between `n/(2t²)` and `n/t² + 1` for the graph of the proof; for `n < t²`, the printed `O(n/t²)` needs another graph. The lemma fails for `n = 1` |
| E21 | Theorem 4.2 as printed holds already for a complete bipartite graph with all edges directed one way. The formal statement asks for strongly connected graphs |
| E18 | The NP-completeness for directed graphs is called a natural extension. It holds, with another count of edges and a choice of directions |
| E17 | The 5-spanner is said to be constructed in polynomial time, without an argument |
| E15, E16 | The proof of Lemma 3.17 chooses the wrong clique unless its path starts at the root, and refers to Lemma 3.14 for a case that it does not cover |
| E10, E12, E14 | Steps in the lemmas on clique trees that fail for the root, for equal cliques, or because an edge is counted in the wrong form |
| E5 | The lower bound said to complement Corollary 2.6 holds for the stretch factor, and not for the number of edges |

The full list is in [`REPORT.md`](docs/Peleg1989/REPORT.md), Sections 3 to 5. The formal proofs follow the paper's, except
where a step fails or an argument is missing; every such place is in its Section 7.

## Trust

- `lake build` succeeds. The only `sorry`s are the Challenge's, by design, and there is no `axiom`.
- [`scripts/Audit.lean`](scripts/Audit.lean) checks that every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext),
  [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- [`scripts/route_check.py`](scripts/route_check.py) checks that each proof uses the results that the paper's proof cites;
  the differences, with their reasons, are in [`route_differences.tsv`](docs/Peleg1989/route_differences.tsv).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- The statements, the proofs, the findings and the account of the literature were checked against the scan of the paper
  and against the sources that were read, by AI reviewers other than their writers. No person has reviewed the proofs.

## Dependencies

| Library | Provides |
| --- | --- |
| Mathlib | graphs, distances, girth, projective planes, Bertrand's postulate |
| [CSLib](https://github.com/leanprover/cslib) (`cslib`) | multi-tape Turing machines |
| [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (`cslib-frontier`) | polynomial-time computability, the theorem of Cook and Levin, Hamming codes, Euler's formula for drawings in the plane |
| [lean4-netsci](https://github.com/formal-network-science/lean4-netsci) (`NetworkScience`), [lean4-netsci-reduction](https://github.com/formal-network-science/lean4-netsci-reduction) (`NetSciReduction`) | the libraries of the collection and of the hub, which every paper of the hub requires |

## Palomar

The submission is in [`palomar/Peleg1989/`](palomar/Peleg1989): [`Challenge.lean`](palomar/Peleg1989/Challenge.lean)
states the theorems of record in the vocabulary of Mathlib and CSLib,
[`Solution.lean`](palomar/Peleg1989/Solution.lean) proves them from the library, and
[`comparator.json`](palomar/Peleg1989/comparator.json) configures Comparator. To run it:

```sh
lake env lake comparator --config=palomar/Peleg1989/comparator.json
```

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Layout

| Path | Contents |
| --- | --- |
| [`Peleg1989/`](Peleg1989) | the paper's library: `Defs` (the definitions of the Challenge), `Section2`, `Section3`, `Section4` |
| [`Peleg1989/Basic/`](Peleg1989/Basic) | general mathematics: chordal graphs, large girth, hypercubes, planar graphs, polynomial time |
| [`Peleg1989/External/`](Peleg1989/External) | the cited results, one directory for each source |
| [`palomar/Peleg1989/`](palomar/Peleg1989) | the Palomar submission |
| [`docs/Peleg1989/`](docs/Peleg1989) | the report, the credits, the routes |
| [`scripts/`](scripts) | the audit, the route check and the checks of the documentation |

## Related work and credits

- Spanners were implicit in the synchronizers of Awerbuch (1985) and introduced for hypercubes by Peleg and Ullman (1987).
  Later work halves the stretch factor of Corollary 2.6 (Althöfer et al., 1993), proves the NP-completeness for every fixed
  `t ≥ 2`, and for directed graphs (Cai, 1994), and finds the least number of edges of the 3-spanners of the hypercubes up
  to lower-order terms (Hamburger, Kostochka and Sidorenko, 1999).
- For chordal graphs, additive spanners contain Theorem 3.18 (Chepoi, Dragan and Yan, 2005) and Theorem 3.7 (Dragan, Yan
  and Lomonosov, 2006). No lower bound on the number of edges of their 3-spanners was found in the literature.
- Lean formalizations of spanners of general graphs and of chordal graph theory exist in
  [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers),
  [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti),
  [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) and the main branch of CSLib Frontier. They are not used here,
  and none has this paper.
- The full account, with sources, is in [`REPORT.md`](docs/Peleg1989/REPORT.md), Section 10; what could come next is in its
  Section 11.
- Written by Claude Code (Claude Opus 5.6) with the
  [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, at the request of The-Anh Vu-Le, who
  maintains it. Details in [`CREDITS.md`](docs/Peleg1989/CREDITS.md).
- License: Apache-2.0 ([`LICENSE`](LICENSE)).
