# Audit of the paper and the formalization

Paper: David Peleg and Alejandro A. Schäffer, *Graph spanners*, Journal of Graph Theory 13 (1) (1989), 99–116,
<https://doi.org/10.1002/jgt.3190130114>. Quotations and page numbers are those of a scan of the journal; there is no TeX
source. Every claim has a label of this formalization, after the paper's number (`thm:3.18`) or,
for a claim without one, after its section (`text:3-girth`). The label is in the docstring of the Lean statement and in
[`paper_routes.tsv`](paper_routes.tsv). A label that ends in `.alg` is the polynomial-time construction of the result.
Numbers in brackets are the paper's references, listed in Section 2.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved, those of the running text and of the figures included, in a
  corrected form where the printed one fails: Lemma 4.1 (E19) and the remarks of E5, E6, E8 and E13. Section 9 lists what
  is left out: accounts of other work.
- "NP-complete" and "polynomial-time constructable" are theorems about the multi-tape Turing machines of CSLib
  (Section 6).
- Every result that the paper cites in a proof, or states as a lemma from another work, is proved: Bertrand's postulate in
  Mathlib, the others in [`Peleg1989/External/`](../../Peleg1989/External) (Section 2).
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that
  every declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- Comparator accepts the Solution against the Challenge, with Lean's kernel and with NanoDa.
- One statement is corrected: Lemma 4.1 needs `n ≥ 2` (E19), and so do the graphs of Theorem 4.2, which are also
  required to be strongly connected (E21).
- The proofs follow the paper's. Section 7 lists the steps where they depart from it, and the claims for which the paper
  gives no argument.

## 1. Summary

| Kind | Findings |
| --- | --- |
| Statements | E19: Lemma 4.1 fails for `n = 1`. E21: Theorem 4.2 as printed says less than the paper wants |
| Steps that fail as written | E7, E10, E12, E14, E15, E16, E20: each has a short repair |
| Gaps | E1, E2, E3, E4, E8, E9, E11, E17, E18, E19 |
| Imprecise claims | E5, E6, E13 |
| Misprints | E22 |
| Missing hypotheses | Section 4: `n ≥ 2` in Lemma 4.1 |
| Redundant hypotheses | Section 5: `k < n` in Lemma 2.3 and Theorem 2.4, among others |
| Use of cited results | correct (Section 2) |

The results of the paper stand. The findings with the most substance are E17 and E18, where polynomial time and the
NP-completeness for directed graphs are asserted without an argument, and E19, where the proof of Lemma 4.1 says nothing
about the edge-connectivity that the lemma claims. The steps that fail as written are in Theorem 3.2 (E7), in the lemmas
on clique trees (E10, E12, E14, E15, E16) and in Lemma 4.1 (E20). E10, E12 and E16 fail only for equal cliques, for the
root, or for a clique whose leader is the root's. E14 and E15 fail for a path already.

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

The paper states each of these results without a proof. Except for the remark on p. 103 that refers to "the arguments of
[1]" (E5), none of its arguments uses more than the statement. The sources were not consulted, and each proof is named by
its argument, without a claim that the source argues in the same way.

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| Whether a bipartite graph has an edge dominating set of size at most `K` is NP-complete | proof of Theorem 2.2, p. 101 | [7], problem (GT2): M. R. Garey and D. S. Johnson, *Computers and Intractability*, 1979 | [`External.GareyJohnson1979.edgeDominatingSet_npComplete`](../../Peleg1989/External/GareyJohnson1979/EdgeDominatingSet.lean#L543) | a reduction from the satisfiability of formulas in conjunctive normal form, NP-complete by the theorem of Cook and Levin in CSLib Frontier |
| Lemma 2.3: a `(log_k n)`-partition with density at most `(k - 1) n` | Theorem 2.4, p. 103 | [1]: B. Awerbuch, J. ACM 32 (1985), 804–823, <https://doi.org/10.1145/4221.4227> | [`External.Awerbuch1985.exists_partition`](../../Peleg1989/External/Awerbuch1985/Partition.lean#L210) | ball growing |
| Lemma 2.7: graphs with girth at least `r` and at least `¼ n^{1 + 1/r}` edges | Theorem 2.9, p. 104 | [3]: B. Bollobás, *Extremal Graph Theory*, 1978 | [`External.Bollobas1978.exists_girth_ge`](../../Peleg1989/External/Bollobas1978/Girth.lean#L76) | a graph maximal among those of bounded degree and large girth |
| Lemma 2.10: the `d`-dimensional cube has a 3-spanner with fewer than `7 · 2^d` edges | p. 104 | [12]: D. Peleg and J. D. Ullman, PODC 1987, 77–85, <https://doi.org/10.1145/41840.41847> | [`External.PelegUllman1987.exists_spanner_cube`](../../Peleg1989/External/PelegUllman1987/Hypercube.lean#L182) | dominating sets of two cubes of half the dimension, from Hamming codes; it gives `4 · 2^d` |
| Every split graph is chordal | p. 104; Lemma 3.3 | [10]: M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, 1980 | [`External.Golumbic1980.isChordal_of_isSplit`](../../Peleg1989/External/Golumbic1980/Chordal.lean#L23) | simplicial vertices |
| A chordal graph with `n` vertices has at most `n` maximal cliques | Theorem 3.2, p. 105; Lemma 3.16 | [10] | [`External.Golumbic1980.card_maxClique_le`](../../Peleg1989/External/Golumbic1980/Chordal.lean#L70) | removal of a simplicial vertex |
| Theorem 3.4: a maximal clique separates a chordal graph into components with at most `n/2` vertices | Lemma 3.5, Theorem 3.7, p. 107 | [9]: J. R. Gilbert, D. J. Rose and A. Edenbrandt, SIAM J. Algebraic Discrete Methods 5 (1984), 306–313, <https://doi.org/10.1137/0605032> | [`External.Gilbert1984.exists_separating_clique`](../../Peleg1989/External/Gilbert1984/Separator.lean#L24) | the Helly property of the subtrees of a clique tree |
| Theorem 3.8: the chordal graphs are the graphs with a clique tree | Lemmas 3.9 to 3.17, p. 108 | [4]: P. Buneman, Discrete Math. 9 (1974), 205–212, <https://doi.org/10.1016/0012-365X(74)90002-8>; [8]: F. Gavril, J. Combin. Theory Ser. B 16 (1974), 47–56, <https://doi.org/10.1016/0095-8956(74)90094-X> | [`External.Gavril1974.isChordal_iff_exists_isCliqueTree`](../../Peleg1989/External/Gavril1974/CliqueTree.lean#L135), [`External.Gavril1974.exists_mem_maxClique_iff`](../../Peleg1989/External/Gavril1974/CliqueTree.lean#L173) | the vertices are added one by one, each simplicial when it is added; conversely, the vertex whose subtree starts farthest from the root is simplicial |

An article on the first problem is M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM J. Appl. Math. 38
(1980), 364–372, <https://doi.org/10.1137/0138030>, whose abstract has the NP-completeness for bipartite graphs of
maximum degree 3.

### Standard facts, from Mathlib or CSLib Frontier

| Fact | Where | In the formalization |
| --- | --- | --- |
| Finite projective planes of prime order exist | Lemma 3.3, p. 105 | [`exists_projectivePlane_of_prime`](../../Peleg1989/Section3/SplitGraph.lean#L179), from Mathlib's projective plane over a field |
| Bertrand's postulate ([11] is cited for it) | Lemma 3.3, p. 107 | `Nat.exists_prime_lt_and_le_two_mul`, through [`exists_prime_sqrt`](../../Peleg1989/Section3/SplitGraph.lean#L220) |
| A connected graph has a tree of shortest paths from any vertex | Theorem 2.4, p. 103; p. 104 | [`exists_spanner_of_partition`](../../Peleg1989/Section2/UpperBound.lean#L72), [`boundedDiameter`](../../Peleg1989/Section2/Families.lean#L194) |
| Planar graphs have `O(n)` edges | p. 104 | [`IsPlanar.ncard_edgeSet_le`](../../Peleg1989/Section2/Planar.lean#L24), with Euler's formula of CSLib Frontier |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| [7] | p. 101 | correct |
| [1], Lemma 2.3 | p. 103 | correct when the distances are inside the clusters (E3) |
| [1], "the arguments of [1]" for a lower bound | p. 103 | not specified; true for the stretch factor, by Theorem 2.9 (E5) |
| Theorem 2.4, for Corollaries 2.5 and 2.6 | p. 103 | outside the stated range in extreme cases, where it still holds (E4) |
| [3], Lemma 2.7 | p. 104 | correct |
| [12], Lemma 2.10 | p. 104 | correct |
| [10] | pp. 104, 105, 113 | correct |
| [11] | p. 107 | correct for `n > 16` (E8) |
| [9], Theorem 3.4 | p. 107 | correct |
| [4], [8], Theorem 3.8 | pp. 108 to 113 | correct |

The other references give context: embeddings of networks ([2]), geometric spanners ([5], [6], with [14] for a
definition), synchronizers ([12], which is also the source of Lemma 2.10) and routing tables ([13]).

## 3. Errors and gaps in the paper

### E1. The graph `G(H)` can be disconnected (p. 101)

The introduction defines spanners for "a connected simple graph". The reduction of Theorem 2.2 sends `H = (X, Y, A)` to
`G(H)`, whose only edges between the part of `X` and the part of `Y` are those of `A`. If `H` has vertices on both sides
and no edge, `G(H)` is not connected. A gap in the reduction to the problem as defined; such an `H` has the empty edge
dominating set, so that its answer is known. [`spannerInstance`](../../Peleg1989/Section2/NPComplete.lean#L115) sends it to a single vertex, and
[`connected_reductionGraph`](../../Peleg1989/Section2/Reduction.lean#L534) proves that `G(H)` is connected otherwise.

### E2. The sizes in the reduction (p. 101)

"`E' = N ∪ A'`, `A' ⊆ A` is a normal solution for `G(H)` iff `A'` is an EDS for `H`." A solution has at most `m` edges by
definition, so that the equivalence needs `|A'| ≤ K` on the right: with `X = {x₁, x₂}`, `Y = {y₁}`, both edges in
`A' = A` and `K = 1`, `A'` is an edge dominating set and `N ∪ A'` has `4 > m = 3` edges. The bound `|N| ≤ |B|` for a
solution `B ∪ A'` is stated without a reason: the triangles of the pairs are edge-disjoint, `N` has two edges in each,
and a 2-spanner keeps at least two. Omissions; the reduction is correct ([`exists_isSpanner_reductionGraph_iff`](../../Peleg1989/Section2/Reduction.lean#L498),
[`isSpanner_normalGraph_of_solution`](../../Peleg1989/Section2/Reduction.lean#L422)).

### E3. The metric of a partition (p. 102)

"For every `u ∈ C_i`, `dist(u, c_i) ≤ k`": the paper does not say whether the distance is that of `G` or that of the
subgraph induced by the cluster. The proof of Theorem 2.4 takes a shortest-paths tree in each cluster, "less than `n`
such edges" in all, with paths of length at most `log_k n`. This needs the distance inside the cluster, and Lemma 2.3
holds with it ([`IsClusterPartition`](../../Peleg1989/Basic/ClusterPartition.lean#L20), [`lemma2_3`](../../Peleg1989/Section2/UpperBound.lean#L21)).

### E4. The range of `k` in Corollaries 2.5 and 2.6 (p. 103)

Theorem 2.4 is stated for `1 < k < n`. "Fixing `k = 2`" needs `n > 2`, and "taking `k = n^{1/r}` for fixed `r ≥ 1`" needs
`r > 1` and `n > 1`. Theorem 2.4 holds for every `k > 1` by the same proof ([`theorem2_4`](../../Peleg1989/Section2/UpperBound.lean#L154)), which covers both corollaries
except for `n ≤ 1` in the second, where `G` has no edge.

### E5. What is a constant factor from the construction (p. 103)

"A complementing lower bound can also be derived from the arguments of [1], demonstrating that for some graphs, the best
possible improvements are only a constant factor from the construction of Corollary 2.6." The paper does not say which
arguments, or which quantity. The sentence is right for the stretch factor, by Theorem 2.9: a spanner with fewer than `¼ n^{1 + 1/r}` edges has a stretch factor above `r - 2`
for some graphs, against `4r + 1` in the corollary ([`corollary2_6_lower_bound`](../../Peleg1989/Section2/LowerBound.lean#L67)). For the number of edges
at the stretch factor `4r + 1` it is false: for an integer `r`, every graph has a `(4r + 1)`-spanner with
`O(n^{1 + 1/(2r)})` edges (Althöfer et al., Section 10), against `O(n^{1 + 1/r})` in the corollary. Theorem 2.9 gives only
`Ω(n^{1 + 1/(4r + 3)})` ([`corollary2_6_lower_bound_exponent`](../../Peleg1989/Section2/LowerBound.lean#L80)). Nothing uses the sentence.

### E6. The girth of the cube, and the lengths in Lemma 2.8 (p. 104)

"Since the `d`-dimensional cube has girth 4": for `d ≤ 1` it has no cycle. Lemma 2.8 needs only a girth of at least 4, so
the conclusion holds. In the proof of Lemma 2.8, the "path of length `t`" has length at most `t`, and the cycle length at
most `t + 1`. Slips ([`egirth_cube`](../../Peleg1989/Section2/Families.lean#L228), [`cube_two_spanner`](../../Peleg1989/Section2/Families.lean#L266), [`lemma2_8`](../../Peleg1989/Section2/LowerBound.lean#L25)).

### E7. The edges added in the first phase of Theorem 3.2 (p. 105)

"… in each such iteration `E'` is augmented by exactly the edges adjacent to the vertex `v` …" An edge at `v` whose maximal
cliques were removed before `v` is chosen is not added. For the chordal graph with the maximal cliques `{0, 1, 2}`,
`{0, 3}`, `{0, 4}`, `{0, 5}`, `{1, 6}`, `{1, 7}`, `{1, 8}`, the first phase can take `0` and then `1`, and the edge
`(1, 2)` is not added. That only edges adjacent to `v` are added is right, and is what the count uses. The strict inequality for the
second phase reads `0 < 0` when no clique remains. The theorem stands ([`exists_starSpanner_ncard_le`](../../Peleg1989/Section3/StarSpanner.lean#L257)).

### E8. Lemma 3.3 for general `n` (p. 107)

"The construction can be extended to general `n` by using Bertrand's postulate … to select an appropriate prime
`√n/4 < q < √n/2`." The construction has `2(q² + q + 1)` vertices, and the paper does not say where the others go. They
can be joined to one point of `X`, which keeps the graph split and connected ([`lemma3_3`](../../Peleg1989/Section3/SplitGraph.lean#L235)). For `n ≤ 16` there is no prime
in the interval. Gaps of no consequence for "infinitely many `n`".

### E9. The lengths `p(K)` need Lemma 3.9 (pp. 110–111)

The leader and the number `p(K)` are defined by the shortest paths from `R` to `K` in the multigraph `H`, and the paper
does not say why there is one. Consecutive maximal cliques on the path of `T` from `R` to `K` share a vertex by Lemma
3.9, so that they are joined by arcs of `H` ([`RootedCliqueTree.reaches_root`](../../Peleg1989/Section3/CliqueTree.lean#L271)).

### E10. A strict inequality in Lemma 3.11 (p. 111)

"If `K₀ = K₁`, then `p(K₁) < p(K₂)`." When `K₁ = K₂`, an ancestor of itself, the two are equal. The lemma claims `≤`,
which holds ([`RootedCliqueTree.lemma3_11`](../../Peleg1989/Section3/CliqueTree.lean#L445)).

### E11. Lemma 3.14 for the root (p. 112)

The proof starts with the final arc of a shortest path from `R` to `K`, which does not exist for `K = R`. There `s(R) = R`
contains `v_R` by definition. A missing case ([`RootedCliqueTree.lemma3_14`](../../Peleg1989/Section3/CliqueTree.lean#L495)).

### E12. Lemma 3.15 for `K₁ = R` (p. 112)

"By definition of suppliers, `p(s(K₁)) < p(K₁)`" fails for `K₁ = R`, where `s(R) = R`. The case is not excluded: the
root `K₁` and the clique `K₅` of the paper's Example satisfy the hypotheses. The lemma holds there: if `v_{K₂} ∈ R`, the arc `R → K₂` gives
`p(K₂) ≤ 1`, and the supplier of `K₂` is `R` ([`RootedCliqueTree.lemma3_15`](../../Peleg1989/Section3/CliqueTree.lean#L541)).

### E13. "The sets `E₃` and `E₄` are not disjoint" (p. 112)

For a complete graph, `R` is the only maximal clique, and `E₄` is empty. The sets have a common edge as soon as `E₄` is
not empty ([`RootedCliqueTree.edges₃_inter_edges₄_nonempty`](../../Peleg1989/Section3/FiveSpanner.lean#L102)), as in the paper's Example ([`edges_overlap`](../../Peleg1989/Section3/Example.lean#L284)). Nothing uses
the sentence.

### E14. The counts in Lemma 3.16 (p. 113)

- "For every `v ≠ v_R`, there is at most one edge of the form `(v, v_K)` in `E₃`." For the path 1, 2, 3, 4, rooted at
  `{1, 2}`, `E₃` has the edges `(2, 1)` and `(3, 2)`, and 1 and 3 are both leaders, so that two edges have this form for
  `v = 2`. The right form is `(v, v_{C(v)})`, and the count is then immediate.
- "For each maximal clique `K ≠ R`, the set `E₄` contains one edge `(v_{s(K)}, v_K)`." There is none when `v_K = v_R`, as
  for `K₄` in the Example. "At most one" is enough.
- That the edge `(w, v_{C(w)})` of `E₃` exists needs `w ≠ v_{C(w)}`, which the paper does not mention. It holds for
  `w ≠ v_R`: a leader `v_K` with `K ≠ R` belongs to the supplier of `K`, which is shallower, so that `K` is not
  `C(v_K)`.

The lemma stands ([`RootedCliqueTree.lemma3_16`](../../Peleg1989/Section3/FiveSpanner.lean#L61)).

### E15. The choice of `J_q` in Lemma 3.17 (p. 113)

"Let `J_q` be the first maximal clique in this path such that `s(J_q) ≠ J₁`." When `J₁ ≠ R`, the clique `J₁` itself is the
first one, since `s(J₁) ≠ J₁`: for the path 1, 2, 3, 4, 5 rooted at `{1, 2}` and the edge `(4, 5)`, `J₁ = {2, 3}` has the
supplier `{1, 2}`. The clique meant is the first one after `J₁`. The argument also needs `C(u) ≠ J₁`, that is
`C(u) ≠ R`, which the paper does not say: "by Corollary 3.13, `s(J_q) = J_{q-1}` and `p < q`" uses a clique after `J₁`
whose supplier is `J₁`. If `C(u) = R`, then `C(w)` shares `u` with the root, so that `s(C(w)) = R = s(C(u))`, a case that
the proof has already excluded ([`RootedCliqueTree.isSupplier_of_isSupplier_ne`](../../Peleg1989/Section3/FiveSpanner.lean#L160)).

### E16. The uses of Lemmas 3.14 and 3.15 in Lemma 3.17 (pp. 113–114)

- "By Lemma 3.14, either `v_{C(u)} = v_{s(C(u))}`, or the edge `(v_{s(C(u))}, v_{C(u)}) ∈ E₄`." The same step is used for
  `C(w)` and, on p. 114, for `J_{q-1}`. `E₄` has the edge only when `v_{C(u)} ≠ v_R`. If the leader of `K ≠ R` is `v_R`, then `K` shares a vertex with the root, its supplier is `R`,
  and the two leaders are identical. Lemma 3.14 does not say this ([`RootedCliqueTree.eq_or_adj_of_isSupplier`](../../Peleg1989/Section3/FiveSpanner.lean#L138)).
- "By Lemma 3.15, `v_{C(w)}` cannot occur in the supplier clique `s(C(u))`." The proof does not use this, and Lemma 3.15
  is used nowhere else.

### E17. Polynomial time in Theorem 3.18 (p. 114)

"… that can be constructed in polynomial time." The paper gives no argument. The steps to justify are a clique tree of
the graph, and the leaders, defined by the set of all shortest paths in a multigraph. [`theorem3_18_polyTime`](../../Peleg1989/Section3/Algorithm.lean#L18) gives an
algorithm: a clique tree from an elimination order of the vertices, and the final arcs from the lengths `p(K)`.

### E18. NP-completeness for directed graphs (p. 114)

"The NP-completeness result is naturally extended to this case." The paper gives no argument, and the count of edges of
Theorem 2.2 does not carry over: when each edge of a triangle is replaced by two opposite arcs, three arcs, those of a
directed cycle, make a 2-spanner of the triangle, and not four, twice the two edges of the undirected one. The extension
holds with another number `m` and with a choice of the directions of the cycles ([`directed_npComplete`](../../Peleg1989/Section4/NPComplete.lean#L195)).

### E19. Lemma 4.1 (p. 114)

- For `t = n = 1` the only directed graph without loops has no edge, while `Ω(n²/t²)` asks for one. The lemma needs
  `n ≥ 2`.
- The lemma claims "`O(n/t²)` directed edge-connectivity", and the proof does not mention the edge-connectivity. The text
  before it promises "dense graphs with high (strong) edge-connectivity", which needs a lower bound.
- For the graph of the proof the edge-connectivity is `p + 1` for `t ≥ 2`, with `p = ⌊(n - t)/t²⌋`
  ([`edgeConnectivity_ringDigraph`](../../Peleg1989/Section4/LowerBound.lean#L308)). It is of the order of `n/t²` for `n ≥ t²`. For `n < t²` it is 1, and not
  `O(n/t²)`: for `n = t` the graph is a directed cycle.

[`lemma4_1`](../../Peleg1989/Section4/LowerBound.lean#L322) proves the lemma for the graph of the proof, with an edge-connectivity between `n/(2t²)` and `n/t² + 1`.
[`lemma4_1_printed`](../../Peleg1989/Section4/LowerBound.lean#L335) proves the printed bound with the constant 2, `2n/t²`. For `n < t²` its graph is not the paper's, but
that of the arcs from one vertex to all the others. A bound `C n/t²` is below 1 for `n < t²/C`, and only graphs that are
not strongly connected satisfy it there.

### E20. The lap around the ring (p. 115)

"Even if the sequence contains `t` edges from `E_p`, the maximum distance it may traverse is `t + t²p ≤ n`; hence it is
not possible to complete a whole lap around the ring." With equality it is possible: for `n = 6` and `t = 2`, two edges of
`E₁` traverse 6. The conclusion holds, since the distance of the sequence and that of the omitted edge are both between
1 and `n`, and are congruent modulo `n`. For `t = 1`, `p = n - 1` and the edges of `E_{n-1}` are loops, which have to be
left out ([`isDirectedSpanner_ringDigraph_iff`](../../Peleg1989/Section4/LowerBound.lean#L135), [`ringDigraph`](../../Peleg1989/Section4/LowerBound.lean#L94)).

### E21. Theorem 4.2 as printed (p. 115)

"For every `t ≥ 1` there are infinitely many `n`-vertex directed graphs for which every `t`-spanner requires `Ω(n²/t²)`
edges." The complete bipartite graph with all edges directed one way, which the paper gives before Lemma 4.1, already
has this property, with `n²/4` edges. The theorem says something new for strongly connected graphs, which is how the
text introduces it, and [`theorem4_2`](../../Peleg1989/Section4/LowerBound.lean#L394) has this condition.

### E22. Misprints and slips

- P. 99: the ratio `dist(u, v, G')/dist(u, v, G)` is `0/0` for `u = v`.
- P. 101: "adjacnet". The set of the edges of the triangles is `E_XY` in the text of p. 101 and `E_xy` in the caption of
  Figure 2, p. 102.
- P. 103: "a single 'intracluster' edge" joins two clusters: "intercluster". The pairs of the partition are `(c_i, C_i)`
  in the definition and `(C_i, c_i)` in the proof.
- P. 106, Figure 4: the example has `q = 1`, which is not a prime. Its plane is a triangle.
- P. 107: in "it is charged to some edge `(y_i, x') ∈ E_c` where `j ≠ i`", `y_i` should be `y_j`.
- P. 108: "aribtrary".
- P. 109, proof of Lemma 3.9: when the path from `v₁` to `v₂` has no edge, `v₁ = v₂` is the shared vertex. The subtree
  property gives `v₄ ∈ K₂` from a clique of `T₂` that contains `v₄`, since the path from `K₃` to it passes through `K₁`
  and `K₂`.
- P. 110, caption of Figure 8: the tree is that of Figure 7, not 6.
- Pp. 113–114: words are missing at the page break, before "implies `p(J_r) ≤ p(J_{q-1}) + 1`".
- P. 114: "the graph `G` contains a (not necessarily simple) path" should have `G'`; "no subgraph is a spanner" means no
  proper subgraph; "the entire graphs".

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| Lemma 4.1 | `n ≥ 2` | `t = n = 1`: no edge | [`lemma4_1`](../../Peleg1989/Section4/LowerBound.lean#L322), [`lemma4_1_printed`](../../Peleg1989/Section4/LowerBound.lean#L335); the graphs of [`theorem4_2`](../../Peleg1989/Section4/LowerBound.lean#L394) have `n ≥ 2` too |

In Theorem 4.2 the strong connectivity is not needed for the printed statement to hold (E21).

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Lemma 2.3, Theorem 2.4, and their algorithms | `k < n` | left out in the library, kept in the Challenge's Theorem 2.4 |
| Corollary 2.6 | `r ≥ 1` | kept: the proof works for every `r > 0` |
| "Any connected induced subgraph of a chordal graph is also chordal" (p. 104) | connected | left out |
| Theorems 2.2, 2.4, 3.2 and 3.7, Lemmas 2.1, 2.8, 3.1, 3.5 and 3.6, Corollaries 2.5 and 2.6 | `G` connected, from the definition of a spanner | left out (Section 6) |
| Lemmas 3.9 to 3.17 | `G` chordal | left out: they take a clique tree, and a graph with a clique tree is chordal |
| Lemma 4.1, Theorem 4.2 | `n ≥ t` | kept: for `2 ≤ n < t` the directed cycle has the property |

## 6. How the formalization reads the paper

- **Graphs.** Undirected graphs are Mathlib's `SimpleGraph`, and directed graphs Mathlib's `Digraph`, on finite types of
  vertices. A subgraph `G' = (V, E')` is a graph on the same vertices with `G' ≤ G`. The graphs of the lower bounds for
  directed graphs have no loops.
- **Spanners.** The paper defines spanners of connected graphs. [`IsSpanner`](../../palomar/Peleg1989/Challenge.lean#L69) compares the distances of the vertices that
  a path of `G` joins, so that a spanner of a disconnected graph spans each component. For a connected graph this is the
  paper's definition ([`isSpanner_iff_of_connected`](../../Peleg1989/Section2/Spanner.lean#L43)). The upper bounds hold for all graphs, and the graphs of the lower
  bounds are connected. The stretch factor is a real number where the paper has one, as in `4 log_k n + 1`.
- **Directed edge-connectivity**, which the paper does not define, is the least number of arcs whose removal leaves a
  directed graph that is not strongly connected ([`edgeConnectivity`](../../palomar/Peleg1989/Challenge.lean#L98)).
- **Directed spanners.** The paper does not define them. [`IsDirectedSpanner`](../../palomar/Peleg1989/Challenge.lean#L86) asks the inequality for every ordered pair
  `(u, v)` with a directed path from `u` to `v`.
- **"Infinitely many `n`-vertex graphs".** Theorem 2.9, Lemma 2.7 and Lemma 3.3 give a graph for every large `n`.
- **The bounds `O(f)` and `Ω(f)`** are stated with constants: `4 log₂ n + 1` and `2n` in Corollary 2.5,
  `n^{1 + 1/r}` in Corollary 2.6, `¼ n^{1 + 1/r}` in Theorem 2.9, `2 n^{1.5}` in Theorem 3.2, an unnamed `c > 0` in Lemma
  3.3, `n + n log₂ n` in Theorem 3.7, `2n - 2` in Theorem 3.18, `n²/(2t²)` in Section 4.
- **The number `r`** of Corollary 2.6, Lemma 2.7 and Theorem 2.9 is real. The girth is `ℕ∞`-valued, infinite for a graph
  without cycles, and at least `r` when it is at least `⌈r⌉`.
- **Partitions.** The distance of a vertex to the center of its cluster is measured in the cluster (E3).
- **Chordal graphs** are defined by induced cycles, as in the paper. [`isChordal_iff_isChordal`](../../Peleg1989/Basic/Chordal/Frontier.lean#L14) proves that they are those
  of CSLib Frontier, defined by chords of closed walks.
- **Planar graphs** are the graphs with a drawing in the plane by simple curves that meet only at common ends.
- **"Optimal spanner".** [`HasOptimalSpanner`](../../Peleg1989/Section2/Families.lean#L23) has one constant for the stretch and one for the number of edges for the
  whole family.
- **Polynomial time** is that of CSLib's multi-tape Turing machines. A graph is given by the list of its vertices and the
  list of its edges, with all numbers in binary ([`encGraph`](../../palomar/Peleg1989/Challenge.lean#L175)). Loops, repetitions and pairs with a vertex that
  is not listed are ignored in the list of edges. [`NPComplete`](../../palomar/Peleg1989/Challenge.lean#L153) quantifies over all problems of NP, with any
  encoding of their instances. The definitions of the Challenge agree with those of CSLib Frontier ([`npComplete_iff`](../../Peleg1989/Basic/PolyTime.lean#L28)).
- **"Polynomial-time constructable"** is a second theorem: one machine computes such an object from every graph. In
  Theorem 2.4 the number `k` is part of the input, as a ratio of two integers. In Corollary 2.6 the number `r` is fixed,
  as the paper says, and the machine depends on it.
- **Theorems 3.2 and 3.7** are proved as existence statements. The paper describes the constructions as algorithms ("We
  now describe an algorithm to construct a 3-spanner", p. 107) and claims no running time.
- **The multigraph `H`** is the relation [`RootedCliqueTree.Arc`](../../Peleg1989/Section3/CliqueTree.lean#L116) between two cliques and a label. The numbering of the
  vertices that chooses the leaders is a linear order.
- **The algorithm of the 3-spanner** is a choice of a separating clique for every set of vertices ([`Separation`](../../Peleg1989/Section3/Separation.lean#L37)), applied
  to the sets that occur.

The one correction of a statement is `n ≥ 2` in Section 4 of the paper (E19). Theorem 4.2 is strengthened (E21).

## 7. Departures from the paper's proofs

The steps where the paper has an argument and the formal proof has another:

| Result | The paper's argument | The formalization's | Why it is necessary | E-item |
| --- | --- | --- | --- | --- |
| Theorem 2.2 | `H` is sent to `G(H)` | an `H` without edges is sent to a single vertex | `G(H)` can be disconnected for such an `H` | E1 |
| Corollary 2.6 | Theorem 2.4 with `k = n^{1/r}` | the same; for `n ≤ 1`, `G` itself | `k` is not greater than 1 | E4 |
| Corollary 2.6, algorithm | `k = n^{1/r}` | `k = n^{d/m}` with `r ≤ m/d < ⌊r⌋ + 1` | an algorithm cannot compare with `n^{1/r}` for every real `r` | |
| Lemma 3.3 | a prime with `√n/4 < q < √n/2` | `q ≤ √n/2`, and the further vertices joined to one point | the paper does not place them | E8 |
| Lemma 3.11 | `p(K₁) < p(K₂)` if `K₀ = K₁` | `p(K₁) ≤ p(K₂)` | fails for `K₁ = K₂` | E10 |
| Lemma 3.14 | the final arc of a path to `K` | `K = R` apart | there is no such arc | E11 |
| Lemma 3.15 | `p(s(K₁)) < p(K₁)` | `K₁ = R` apart | fails for the root | E12 |
| Lemma 3.16 | at most one edge `(v, v_K)` of `E₃` for each `v ≠ v_R` | the edges `(w, v_{C(w)})` | the printed count fails | E14 |
| Lemma 3.16 | one edge of `E₄` for each `K ≠ R` | at most one | there is none when `v_K = v_R` | E14 |
| Lemma 3.17 | `J_q` is the first clique whose supplier is not `J₁` | the first one after `J₁` | `J₁` itself can have another supplier | E15 |
| Lemma 3.17 | Corollary 3.13 on the path from `J₁` | `C(u) = R` is excluded first | the corollary needs a clique after `J₁` whose supplier is `J₁` | E15 |
| Lemma 3.17 | Lemma 3.14 for the edge of `E₄` | `v_K = v_R` apart | the lemma does not cover it | E16 |
| Lemma 3.17 | the cases `u = v_{C(w)}` and `v_{C(u)} = v_{C(w)}` first, and Lemma 3.15 | one path for all cases | the paper does not use what Lemma 3.15 gives | E16 |
| Lemma 4.1 | no whole lap around the ring | distances between 1 and `n`, congruent modulo `n` | a whole lap is possible | E20 |
| Lemma 4.1 | the edges of `E_{n-1}` for `t = 1` | left out | they are loops | E20 |

The claims for which the paper gives no argument, or only a word, and what the formalization proves:

| Claim | The formalization's argument |
| --- | --- |
| Lemma 2.1 (p. 100) | the edges of a shortest path are replaced one by one |
| `\|N\| ≤ \|B\|` in Theorem 2.2 (E2) | at least two edges in each of the edge-disjoint triangles |
| "Membership in NP is immediate" (p. 101) | the spanner is the certificate, and its distances are checked by balls |
| the time of the constructions of Section 2 (pp. 102–103) | the partition is computed by growing balls in the list of the remaining vertices |
| the classes of graphs of p. 104 | the edges are counted; Euler's formula for planar graphs |
| connected chordal graphs are trees or have girth 3 (p. 104) | a shortest cycle is induced |
| the lower bound that complements Corollary 2.6 (E5) | Theorem 2.9, from [3], and not the arguments of [1] |
| a path from `R` to `K` in `H` exists (E9) | Lemma 3.9 along the path of `T` |
| the edges `(w, v_{C(w)})` of `E₃` exist (E14) | a leader belongs to the supplier of its clique |
| "The sets `E₃` and `E₄` are not disjoint" (E13) | the first clique below the root whose leader is not `v_R` gives a common edge |
| the time of Theorem 3.18 (E17) | a clique tree from an elimination order; the final arcs of the shortest paths from the lengths `p(K)` |
| NP-completeness for directed graphs (E18) | the triangles become directed cycles, whose directions follow the star components of a minimal edge dominating set |
| the edge-connectivity in Lemma 4.1 (E19) | the graph is a directed Cayley graph of a cyclic group: each distance outside the stabilizer of a set of vertices gives as many leaving edges as the stabilizer has elements |
| the printed bound of Lemma 4.1 for `n < t²` (E19) | the edges from one vertex to all the others |

Cited results are proved by the arguments of Section 2.

## 8. What each result depends on

"Another form" is a second statement of the same claim. The cited results are those of Section 2. For Theorem 2.4 and its
corollaries, the algorithms prove the bounds of Lemma 2.3 again for the partition that they compute, so that they do not
use [1] as a cited result.

| Label | Lean | Results from prior work used |
| --- | --- | --- |
| `lem:2.1` | [`lemma2_1`](../../Peleg1989/Section2/Spanner.lean#L17) | none |
| `ext:gt2` | [`External.GareyJohnson1979.edgeDominatingSet_npComplete`](../../Peleg1989/External/GareyJohnson1979/EdgeDominatingSet.lean#L543) | none |
| `thm:2.2` | [`theorem2_2`](../../Peleg1989/Section2/NPComplete.lean#L233) | [7] |
| `thm:2.2.two` | [`theorem2_2_two`](../../Peleg1989/Section2/NPComplete.lean#L238) | [7] |
| `fig:2` | [`figure2_ncard`](../../Peleg1989/Section2/Reduction.lean#L565) | none |
| `fig:3` | [`figure3_isSpanner`](../../Peleg1989/Section2/Reduction.lean#L573) | none |
| `lem:2.3` | [`lemma2_3`](../../Peleg1989/Section2/UpperBound.lean#L21) | [1] |
| `lem:2.3.alg` | [`lemma2_3_polyTime`](../../Peleg1989/Section2/Algorithm.lean#L42) | none |
| `thm:2.4` | [`theorem2_4`](../../Peleg1989/Section2/UpperBound.lean#L154) | [1] |
| `thm:2.4.alg` | [`theorem2_4_polyTime`](../../Peleg1989/Section2/Algorithm.lean#L69) | none |
| `cor:2.5` | [`corollary2_5`](../../Peleg1989/Section2/UpperBound.lean#L165) | [1] |
| `cor:2.5.alg` | [`corollary2_5_polyTime`](../../Peleg1989/Section2/Algorithm.lean#L86) | none |
| `cor:2.6` | [`corollary2_6`](../../Peleg1989/Section2/UpperBound.lean#L175) | [1] |
| `cor:2.6.alg` | [`corollary2_6_polyTime`](../../Peleg1989/Section2/Algorithm.lean#L104) | none |
| `lem:2.7` | [`lemma2_7`](../../Peleg1989/Section2/LowerBound.lean#L18) | [3] |
| `lem:2.8` | [`lemma2_8`](../../Peleg1989/Section2/LowerBound.lean#L25) | none |
| `thm:2.9` | [`theorem2_9`](../../Peleg1989/Section2/LowerBound.lean#L52) | [3] |
| `text:2-tight` | [`corollary2_6_lower_bound`](../../Peleg1989/Section2/LowerBound.lean#L67) | [3] |
| `text:2-tight.exponent` | [`corollary2_6_lower_bound_exponent`](../../Peleg1989/Section2/LowerBound.lean#L80) | [3] |
| `text:2-sparse` | [`hasOptimalSpanner_of_linear`](../../Peleg1989/Section2/Families.lean#L31) | none |
| `text:2-degree` | [`boundedDegree_subset`](../../Peleg1989/Section2/Families.lean#L38) | none |
| `text:2-networks` | [`networks_subset`](../../Peleg1989/Section2/Families.lean#L156) | none |
| `text:2-planar` | [`planar_subset`](../../Peleg1989/Section2/Planar.lean#L32) | none |
| `text:2-diameter` | [`boundedDiameter`](../../Peleg1989/Section2/Families.lean#L194) | none |
| `text:2-cube-girth` | [`egirth_cube`](../../Peleg1989/Section2/Families.lean#L228) | none |
| `text:2-cube-spanner` | [`cube_two_spanner`](../../Peleg1989/Section2/Families.lean#L266) | none |
| `text:2-cubes` | [`hasOptimalSpanner_cube`](../../Peleg1989/Section2/Families.lean#L291) | [12] |
| `lem:2.10` | [`lemma2_10`](../../Peleg1989/Section2/Families.lean#L283) | [12] |
| `text:3-split` | [`isChordal_of_isSplit`](../../Peleg1989/Section3/StarSpanner.lean#L20) | [10], split graphs |
| `text:3-girth` | [`isTree_or_egirth_eq_three`](../../Peleg1989/Section3/StarSpanner.lean#L81) | none |
| `text:3-induced` | [`IsChordal.induce`](../../Peleg1989/Section3/StarSpanner.lean#L97) | none |
| `ext:max-cliques` | [`External.Golumbic1980.card_maxClique_le`](../../Peleg1989/External/Golumbic1980/Chordal.lean#L70) | none |
| `lem:3.1` | [`lemma3_1`](../../Peleg1989/Section3/StarSpanner.lean#L139) | none |
| `thm:3.2` | [`theorem3_2`](../../Peleg1989/Section3/StarSpanner.lean#L290) | [10], maximal cliques |
| `lem:3.3` | [`lemma3_3`](../../Peleg1989/Section3/SplitGraph.lean#L235) | [10], split graphs |
| `fig:5` | [`figure5_isSpanner`](../../Peleg1989/Section3/SplitGraph.lean#L295) | none |
| `thm:3.4` | [`theorem3_4`](../../Peleg1989/Section3/Separation.lean#L21) | [9] |
| `text:3-disjoint` | [`Separation.disjoint_edges`](../../Peleg1989/Section3/Separation.lean#L226) | none |
| `text:3-iterations` | [`Separation.le_logb_of_nonempty_level`](../../Peleg1989/Section3/Separation.lean#L208) | none |
| `lem:3.5` | [`Separation.lemma3_5`](../../Peleg1989/Section3/Separation.lean#L324) | none |
| `lem:3.6` | [`Separation.lemma3_6`](../../Peleg1989/Section3/Separation.lean#L371) | none |
| `thm:3.7` | [`theorem3_7`](../../Peleg1989/Section3/Separation.lean#L450) | [9] |
| `thm:3.8` | [`theorem3_8`](../../Peleg1989/Section3/CliqueTree.lean#L25) | [4], [8] |
| `ex:6` | [`figure6_spec`](../../Peleg1989/Section3/Example.lean#L244) | [4], [8] |
| `ex:6`, another form | [`figure7_spec`](../../Peleg1989/Section3/Example.lean#L252) | none |
| `lem:3.9` | [`lemma3_9`](../../Peleg1989/Section3/CliqueTree.lean#L65) | [4], [8] |
| `text:3-share` | [`share_vertex_not_adj`](../../Peleg1989/Section3/Example.lean#L274) | none |
| `lem:3.10` | [`RootedCliqueTree.lemma3_10`](../../Peleg1989/Section3/CliqueTree.lean#L402) | none |
| `lem:3.11` | [`RootedCliqueTree.lemma3_11`](../../Peleg1989/Section3/CliqueTree.lean#L445) | [4], [8] |
| `lem:3.12` | [`RootedCliqueTree.lemma3_12`](../../Peleg1989/Section3/CliqueTree.lean#L453) | [4], [8] |
| `cor:3.13` | [`RootedCliqueTree.corollary3_13`](../../Peleg1989/Section3/CliqueTree.lean#L471) | [4], [8] |
| `text:3-shallowest` | [`RootedCliqueTree.existsUnique_isShallowest`](../../Peleg1989/Section3/CliqueTree.lean#L384) | none |
| `lem:3.14` | [`RootedCliqueTree.lemma3_14`](../../Peleg1989/Section3/CliqueTree.lean#L495) | [4], [8] |
| `lem:3.15` | [`RootedCliqueTree.lemma3_15`](../../Peleg1989/Section3/CliqueTree.lean#L541) | [4], [8] |
| `text:3-e4` | [`RootedCliqueTree.edges_subset`](../../Peleg1989/Section3/FiveSpanner.lean#L38) | [4], [8] |
| `text:3-overlap` | [`edges_overlap`](../../Peleg1989/Section3/Example.lean#L284) | [4], [8] |
| `text:3-overlap`, another form | [`RootedCliqueTree.edges₃_inter_edges₄_nonempty`](../../Peleg1989/Section3/FiveSpanner.lean#L102) | [4], [8] |
| `lem:3.16` | [`RootedCliqueTree.lemma3_16`](../../Peleg1989/Section3/FiveSpanner.lean#L61) | [10], maximal cliques, [4], [8] |
| `lem:3.17` | [`RootedCliqueTree.lemma3_17`](../../Peleg1989/Section3/FiveSpanner.lean#L323) | [4], [8] |
| `thm:3.18` | [`theorem3_18`](../../Peleg1989/Section3/FiveSpanner.lean#L381) | [10], maximal cliques, [4], [8] |
| `thm:3.18.alg` | [`theorem3_18_polyTime`](../../Peleg1989/Section3/Algorithm.lean#L18) | [10], maximal cliques, [4], [8] |
| `text:4-np` | [`directed_npComplete`](../../Peleg1989/Section4/NPComplete.lean#L195) | [7] |
| `text:4-unique` | [`eq_of_uniquePaths`](../../Peleg1989/Section4/LowerBound.lean#L41) | none |
| `text:4-bipartite` | [`bipartiteDigraph_spec`](../../Peleg1989/Section4/LowerBound.lean#L59) | none |
| `lem:4.1` | [`lemma4_1`](../../Peleg1989/Section4/LowerBound.lean#L322) | none |
| `lem:4.1`, another form | [`lemma4_1_printed`](../../Peleg1989/Section4/LowerBound.lean#L335) | none |
| `thm:4.2` | [`theorem4_2`](../../Peleg1989/Section4/LowerBound.lean#L394) | none |
| `fig:10` | [`figure10`](../../Peleg1989/Section4/LowerBound.lean#L406) | none |

[`scripts/route_check.py`](../../scripts/route_check.py) compares the results that each formal proof uses with those
that the paper's proof cites ([`paper_routes.tsv`](paper_routes.tsv)). They agree, except for the differences in
[`route_differences.tsv`](route_differences.tsv), each with its reason.

## 9. Not formalized

The sentence before Lemma 4.1 on "dense graphs with high (strong) edge-connectivity" is contained in [`lemma4_1`](../../Peleg1989/Section4/LowerBound.lean#L322).
Figure 9 illustrates the proof of Lemma 3.17 and has no statement of its own. The rest is accounts of other work, which no
proof of the paper uses:

- the relation of spanners to synchronizers [12] and to routing tables [13] (p. 99);
- the dilation of embeddings in universal networks [2], and the spanners of points in the plane from Delaunay
  triangulations [5], [6] (p. 100);
- the algorithm of [9] that finds a separating clique in time `O(|E|)` (p. 107).

## 10. The paper in the literature

From the paper's own account and a search of 2026-12-26: the web, arXiv, Crossref, Semantic Scholar's lists of citing
works, zbMATH Open, GitHub and the Archive of Formal Proofs. MathSciNet was not consulted. Of the works that cite the
paper, those closest to its results are listed. "Abstract only" marks a work of which only the abstract was read, and
"through" one read only in the account of another. No erratum or correction of the paper was found.

### Before the paper

- Spanners are implicit in the synchronizers of Awerbuch [1] and explicit in D. Peleg and J. D. Ullman, "An optimal
  synchronizer for the hypercube" [12], which has the 3-spanner of the cube. The paper gives the definition for general
  graphs and studies which classes have sparse spanners.
- L. P. Chew [5] and D. P. Dobkin, S. J. Friedman and K. J. Supowit [6] had shown that Delaunay triangulations are sparse
  spanners of the points of the plane, by the paper's account.
- Theorem 2.4 is the construction of [1], as the paper says, with the partition of Lemma 2.3.
- The NP-completeness of the edge dominating set problem, the source of the reduction, is in Yannakakis and Gavril
  (1980), Section 2 above.

### Concurrent work

None was found on the same questions within a year of the paper. The preliminary version of the article of Althöfer et al.
below is I. Althöfer, G. Das, D. Dobkin and D. Joseph, "Generating sparse spanners for weighted graphs", SWAT 90, LNCS
447 (1990), 26–37, <https://doi.org/10.1007/3-540-52846-6_75>.

### Since the paper

General graphs:

- I. Althöfer, G. Das, D. Dobkin, D. Joseph and J. Soares, "On sparse spanners of weighted graphs", Discrete Comput.
  Geom. 9 (1993), 81–100, <https://doi.org/10.1007/BF02189308>: for `t > 0`, a greedy algorithm gives every weighted
  graph a `(2t + 1)`-spanner with fewer than `n ⌈n^{1/t}⌉` edges. At the same number of edges this halves the stretch
  factor `4t + 1` of Corollary 2.6. By the bound on the edges of graphs of large girth, the same algorithm gives
  `(2k - 1)`-spanners with `O(n^{1 + 1/k})` edges, as Thorup and Zwick recall. The article has the paper's Lemma 2.8 as its
  Lemma 7, and its Theorem 4 has graphs whose `(2t + 1)`-spanners need more than `c n^{1 + 4/(3(2t + 3))}` edges, which
  improves the exponent of Theorem 2.9.
- M. Thorup and U. Zwick, "Approximate distance oracles", J. ACM 52 (2005), 1–24, <https://doi.org/10.1145/1044731.1044732>,
  and S. Baswana and S. Sen, Random Structures Algorithms 30 (2007), 532–563, <https://doi.org/10.1002/rsa.20130>
  (abstract only; the bounds through later papers): `(2k - 1)`-spanners of weighted graphs with an expected
  `O(k n^{1 + 1/k})` edges, in expected time `O(k m n^{1/k})` and `O(k m)`. M. Elkin and O. Neiman, ACM Trans. Algorithms
  15 (2019), no. 1, <https://doi.org/10.1145/3274651>, come closer to `n^{1 + 1/k}` edges with fast algorithms, and mention
  an unpublished construction of S. Halperin and U. Zwick (1996) for unweighted graphs, with `n^{1 + 1/k} + n` edges.
- F. Lazebnik, V. A. Ustimenko and A. J. Woldar, "A new series of dense graphs of high girth", Bull. Amer. Math. Soc. 32
  (1995), 73–79, <https://doi.org/10.1090/S0273-0979-1995-00569-0>: graphs without cycles of length at most `2s + 1` and
  with `Ω(n^{1 + 2/(3s - 3 + ε)})` edges for `s ≥ 2`, `ε = 0` for odd `s` and 1 for even `s`. With Lemma 2.8 they improve the
  exponent of Theorem 2.9. Whether `1 + 1/s` is possible is the girth conjecture of Erdős, open for `s = 4` and for
  `s ≥ 6`.
- B. Awerbuch and D. Peleg, "Sparse partitions", FOCS 1990, 503–513, <https://doi.org/10.1109/FSCS.1990.89571>, extend the
  partitions to covers of a graph by clusters, and use Theorem 2.9 for their lower bound.

NP-completeness and approximation:

- L. Cai, "NP-completeness of minimum spanner problems", Discrete Appl. Math. 48 (1994), 187–194,
  <https://doi.org/10.1016/0166-218X(94)90073-6> (abstract only): the problem of Theorem 2.2 is NP-complete for each fixed
  `t ≥ 2`, also on bipartite graphs for fixed `t ≥ 3`, and so is the problem for directed graphs, even for oriented graphs
  with fixed `t ≥ 3`. The paper asserts the directed case without an argument (E18).
- The problem is NP-hard on planar graphs for each `t ≥ 2`: U. Brandes and D. Handke, Discrete Math. Theor. Comput. Sci. 3
  (1998), 1–10, <https://doi.org/10.46298/dmtcs.257>, for `t ≥ 5`, and Y. Kobayashi, Theoret. Comput. Sci. 746 (2018),
  88–97, <https://doi.org/10.1016/j.tcs.2018.06.031>, for the others. G. Venkatesan, U. Rotics, M. S. Madanlal, J. A.
  Makowsky and C. Pandu Rangan, Inform. and Comput. 136 (1997), 143–164, <https://doi.org/10.1006/inco.1997.2641>
  (abstract only), settle its complexity for various values of `t` on chordal, split, bipartite and convex bipartite
  graphs.
- G. Kortsarz and D. Peleg, "Generating sparse 2-spanners", J. Algorithms 17 (1994), 222–236,
  <https://doi.org/10.1006/jagm.1994.1032>: the least number of edges of a 2-spanner is approximated within
  `O(log (|E|/|V|))`. For `t ≥ 3`, M. Dinitz, G. Kortsarz and R. Raz, ACM Trans. Algorithms 12 (2016), article 25,
  <https://doi.org/10.1145/2818375>, exclude a ratio below `2^{(log^{1-ε} n)/t}` under a complexity assumption.

Hypercubes:

- P. Hamburger, A. V. Kostochka and A. Sidorenko, "Hypercube subgraphs with local detours", J. Graph Theory 30 (1999),
  101–111, <https://doi.org/10.1002/(SICI)1097-0118(199902)30:2%3C101::AID-JGT4%3E3.0.CO;2-9>: the least number of edges of
  a 3-spanner of the `d`-dimensional cube is `(3 + o(1)) 2^d`. The upper bound uses dominating sets of two cubes of half
  the dimension, as the proof of Section 2 does.
- W. Duckworth and M. Zito, "Sparse hypercube 3-spanners", Discrete Appl. Math. 103 (2000), 289–295,
  <https://doi.org/10.1016/S0166-218X(99)00246-2> (abstract only): a 3-spanner of the `d`-dimensional cube with at most
  `4 · 2^d` edges for every `d`, against `7 · 2^d` in Lemma 2.10. The proof of Section 2 gives the same bound.
- P. Gregor, "On hypercube 3-spanners", <https://ktiml.mff.cuni.cz/~gregor/OnHypercube3Spanners.pdf>, a manuscript
  without a venue, claims at most `3.5 · 2^d` edges.

Chordal graphs. An additive `c`-spanner is a subgraph whose distances exceed those of the graph by at most `c`; it is a
`(c + 1)`-spanner.

- V. D. Chepoi, F. F. Dragan and C. Yan, "Additive sparse spanners for graphs with bounded length of largest induced
  cycle", Theoret. Comput. Sci. 347 (2005), 54–75, <https://doi.org/10.1016/j.tcs.2005.05.017>: every chordal graph has an
  additive 4-spanner with at most `2n - 2` edges, found in linear time. This contains Theorem 3.18, with the same number
  of edges, by another proof, on the layers of a breadth-first search. Their Theorem 3 gives an additive 3-spanner with
  `O(n log n)` edges.
- F. F. Dragan, C. Yan and I. Lomonosov, "Collective tree spanners of graphs", SIAM J. Discrete Math. 20 (2006), 240–260,
  <https://doi.org/10.1137/S089548010444167X>: every chordal graph has an additive 2-spanner with at most `(n - 1) log₂ n`
  edges. This contains Theorem 3.7. The proof has the paper's separating cliques, with a tree of shortest paths from each.
- Y. Dourisboure, F. F. Dragan, C. Gavoille and C. Yan, "Spanners for bounded tree-length graphs", Theoret. Comput. Sci.
  383 (2007), 34–44, <https://doi.org/10.1016/j.tcs.2007.03.058>, list the best constructions for chordal graphs:
  `Θ(n^{3/2})` edges for the stretch factor 2, from this paper, `O(n log n)` for 3, and `Θ(n)` for an additive 4. Their
  Theorem 1 gives every graph of tree-length `δ` an additive `2δ`-spanner with at most `(δ + log n)(n - 1)` edges. Chordal
  graphs have `δ = 1`, so that this also contains Theorem 3.7.
- D. G. Corneil, F. F. Dragan, E. Köhler and Y. Xiang, "Lower bounds on collective additive spanners" (2025),
  <https://arxiv.org/abs/2504.18508>: no constant number of spanning trees gives every chordal graph, for each pair of
  vertices, a tree whose distance exceeds that of the graph by at most 3. Interval graphs have additive 1-spanners with at
  most `2n - D - 2` edges, `D` the diameter.
- A. Brandstädt, F. F. Dragan, H.-O. Le and V. B. Le, "Tree spanners on chordal graphs: complexity and algorithms",
  Theoret. Comput. Sci. 310 (2004), 329–354, <https://doi.org/10.1016/S0304-3975(03)00424-9>: whether a chordal graph has a
  `t`-spanner that is a tree is NP-complete for each `t ≥ 4`. The article recalls as known that split graphs, those of
  Lemma 3.3 included, have 3-spanners that are trees. For chordal graphs, D. Kratsch, H.-O. Le, H. Müller, E. Prisner and D.
  Wagner, SIAM J. Discrete Math. 17 (2003), 332–340, <https://doi.org/10.1137/S0895480195295471> (through later papers),
  show that no constant stretch factor is enough for a tree.

Directed graphs:

- Later work on directed graphs also uses other notions. L. Roditty, M. Thorup and U. Zwick, "Roundtrip spanners and
  roundtrip routing in directed graphs", ACM Trans. Algorithms 4 (2008), article 29,
  <https://doi.org/10.1145/1367064.1367069> (abstract only), measure `dist(u, v) + dist(v, u)` and recover bounds like
  those for undirected graphs. In the transitive-closure spanners of A. Bhattacharyya, E. Grigorescu, K. Jung, S.
  Raskhodnikova and D. P. Woodruff, SIAM J. Comput. 41 (2012), 1380–1425, <https://doi.org/10.1137/110826655>, the
  spanner may use every edge of the transitive closure.

A survey: R. Ahmed, G. Bodwin, F. D. Sahneh, K. Hamm, M. J. Latifi Jebelli, S. Kobourov and R. Spence, "Graph spanners: a
tutorial review", Computer Science Review 37 (2020), 100253, <https://doi.org/10.1016/j.cosrev.2020.100253>. It repeats the
reduction of Theorem 2.2, and does not mention the later results on chordal graphs.

### Formalizations

No formalization of the paper was found. Related ones, not used here except CSLib Frontier:

- [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) (Lean 4): spanners, with the greedy
  bound `n (n^{1/k} + 1)` for the stretch factor `2k - 1`; dense graphs of large girth; chordal graphs with their
  elimination orders and clique trees.
- [TauCetiProject/TauCeti](https://github.com/TauCetiProject/TauCeti) (Lean 4): Dirac's theorem and simplicial vertices.
  [LeanPool/lean-pool](https://github.com/LeanPool/lean-pool) (Lean 4): clique trees of chordal graphs.
- [CSLib Frontier](https://github.com/cslib-community/cslib-frontier) (Lean 4): what this repository uses, namely the
  definition of chordal graphs, polynomial time, the theorem of Cook and Levin, Hamming codes and Euler's formula. Its main
  branch also has Dirac's theorem, the Helly property of subtrees and Gavril's characterization, which are not in the
  commit used here.
- The companion repositories of formal-papers have later constructions of spanners: that of Elkin and Neiman, with the
  greedy algorithm ([arXiv:2107.02018](https://github.com/google-deepmind/formal-papers-2021/tree/main/arxiv/2107.02018)); a
  deterministic `(2k - 1)`-spanner after Roditty, Thorup and Zwick
  ([arXiv:2304.14184](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2304.14184)); and 3-spanners
  with `O(n)` edges of bipartite intersection graphs of intervals
  ([arXiv:2504.05861](https://github.com/google-deepmind/formal-papers-2025/tree/main/arxiv/2504.05861)).
- The Archive of Formal Proofs (Isabelle) has the theorem of Cook and Levin (`Cook_Levin`) and graphs of large girth and
  chromatic number (`Girth_Chromatic`).
- B. Arneson and P. Rudnicki, "Chordal graphs", Formalized Mathematics 14 (2006), 79–92,
  <https://doi.org/10.2478/v10037-006-0010-3> (Mizar): chordal graphs and elimination orders.

The searches found no formalization of spanners of chordal graphs, of 3-spanners of the cube, of the lower bounds for
directed graphs, or of the NP-completeness of a spanner problem or of Edge Dominating Set.

## 11. What's next

### Open directions

- **The 3-spanners of chordal graphs.** Does every chordal graph have a 3-spanner with `O(n)` edges? The upper bound
  `O(n log n)` of Theorem 3.7 has no matching lower bound in the works of Section 10, and split graphs cannot give one,
  since they have 3-spanners that are trees. Interval graphs cannot either: they have additive 1-spanners with fewer than
  `2n` edges. The same question is open there for the stretch factor 4, for which only bounds of the order of Theorem 3.7
  are known.
- **The constant of Theorem 3.18.** Is `2n - 2` the least number of edges, up to lower-order terms, for the stretch factor
  5? For each stretch factor, a constant greater than 1 is necessary, by copies of a chordal graph without a tree
  spanner glued at a vertex. The bound comes from two sets of `n - 1` edges that have a common edge unless `E₄` is empty
  (E13), and how large this overlap can be made has not been studied here. For large stretch factors the best constant
  tends to 1: a breadth-first search tree, with the stars of Chepoi, Dragan and Yan in every `r`-th layer only, is a
  `(2r + 3)`-spanner with at most `(1 + 1/r) n` edges (checked on paper).
- **Hypercubes.** The least number of edges of a 3-spanner of the `d`-dimensional cube is `(3 + o(1)) 2^d` (Section 10).
  Are `3 · 2^d` edges enough for every `d`?

### Simpler proofs

- **Lemma 3.17**, the step `s(C(w)) = J_{q-1}`, `s(J_{q-1}) = s(C(u))`. The paper follows the path `J₁, …, J_r` and uses
  Corollary 3.13. By Lemma 3.11 alone: `u` is in `C(u)` and in `C(w)`, so that `p(C(u)) ≤ p(C(w)) ≤ p(C(u)) + 1`. If the two
  lengths are equal, so are the suppliers. Otherwise `s(C(w))` is `C(u)` or a descendant of it, with the same length,
  and has the supplier of `C(u)`. This removes Lemma 3.12 and Corollary 3.13 from the proof of Theorem 3.18. Proved in Lean:
  [`RootedCliqueTree.isSupplier_of_isSupplier_ne'`](../../Peleg1989/Section3/FiveSpanner.lean#L288), which no other proof uses.
- **Lemma 3.15** is not needed for Theorem 3.18 (E16).
- **Theorem 2.4**, with half the stretch factor. When the ball growing makes a cluster `B_j`, join every remaining vertex
  of `B_{j+1} \ B_j` to one neighbor in `B_j`, instead of taking one edge for each pair of neighboring clusters. The
  cluster gives at most `(k - 1)|B_j|` such edges, `k n` in all with the trees, and an edge `(u, w)` that leaves the
  cluster of `u` is replaced by a path of length at most `2 log_k n + 1`. For `k = n^{1/r}` with an integer `r` the radius
  of a cluster is at most `r - 1`, which gives a `(2r - 1)`-spanner with at most `n^{1 + 1/r}` edges. This is the known
  trade-off for unweighted graphs, which Elkin and Neiman attribute to Halperin and Zwick (1996), by the paper's
  construction. Checked on paper and on random graphs.
- **Lemma 4.1**, with better bounds. Replace each vertex of the directed cycle of length `t ≥ 2` by a set of `⌊n/t⌋` or
  `⌈n/t⌉` vertices, with all edges from each set to the next. A path from the start of an edge to its end has length 1 or at
  least `t + 1`, so that the graph is its own only `t`-spanner. For every `n ≥ t` it has at least `n²/(4t)` edges, against
  `n²/(2t²)`, and its edge-connectivity is `⌊n/t⌋`. No graph whose only `t`-spanner is itself has an edge-connectivity above
  `⌈n/t⌉`: the first `t` vertices of a shortest detour of an edge have no common successor but the next vertex of the
  detour, so that their out-degrees add up to at most `n + t - 1`. Checked on paper, and the construction by computer for
  small `n` and `t`.
- **The leaders.** For `K ≠ R`, the arcs of `A_t(K)` start at the shallowest ancestor of `K` that shares a vertex with
  `K`, by Lemma 3.11, so that `v_K` can be defined without the lengths `p`: the lowest vertex that `K` shares with this
  ancestor. The suppliers still need the lengths. Checked on paper.

### The formalization

- [`Peleg1989/Basic/Chordal/`](../../Peleg1989/Basic/Chordal) is a theory of finite chordal graphs: simplicial vertices,
  Dirac's theorem, maximal cliques, clique trees and the Helly property of subtrees. It depends on Mathlib and on the
  definitions of the Challenge. It overlaps with the other formalizations of chordal graphs in Section 10; what they lack
  would fit Mathlib's `Combinatorics/SimpleGraph/`, or a package of its own.
- [`Peleg1989/Basic/LargeGirth.lean`](../../Peleg1989/Basic/LargeGirth.lean), the Hamming dominating sets and the edge bound
  of planar graphs are also independent of spanners.
- The NP-completeness of Edge Dominating Set for bipartite graphs is a natural entry for a library of NP-complete
  problems.
- The bounds of Dragan, Yan and Lomonosov and of Chepoi, Dragan and Yan, which contain Theorems 3.7 and 3.18, could be
  proved with the separators and the clique trees of this repository.
