# Buneman 1974 and Gavril 1974: clique trees

- P. Buneman, "A characterisation of rigid circuit graphs", Discrete Math. 9 (1974), 205–212,
  <https://doi.org/10.1016/0012-365X(74)90002-8>. Reference [4] of the paper.
- F. Gavril, "The intersection graphs of subtrees in trees are exactly the chordal graphs", J. Combin.
  Theory Ser. B 16 (1974), 47–56, <https://doi.org/10.1016/0095-8956(74)90094-X>. Reference [8] of the
  paper.

**Statement** (Theorem 3.8 of the paper, p. 108). `G` is chordal if and only if there is a tree `T`
over its maximal cliques such that for every vertex `v` the maximal cliques that contain `v` induce a
subtree. The subtrees of two distinct vertices intersect if and only if the vertices are adjacent.

[`CliqueTree.lean`](CliqueTree.lean), [`External.Gavril1974.isChordal_iff_exists_isCliqueTree`](CliqueTree.lean#L135) and
[`External.Gavril1974.exists_mem_maxClique_iff`](CliqueTree.lean#L173). Clique trees are [`IsCliqueTree`](../../Basic/Chordal/Defs.lean#L22) in
[`Basic/Chordal/Defs.lean`](../../Basic/Chordal/Defs.lean).

**Use.** The clique trees of the 5-spanner, Lemmas 3.9 to 3.17, and here also the proof of
Theorem 3.4.

**Proof.** From left to right, the vertices are added one by one, each of them simplicial when it is
added (Dirac's theorem, in [`Basic/Chordal/Simplicial.lean`](../../Basic/Chordal/Simplicial.lean)).
From right to left, the vertex whose subtree starts farthest from the root is simplicial. The articles
were not consulted.
