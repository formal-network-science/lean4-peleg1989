# Golumbic 1980: two facts on chordal graphs

M. C. Golumbic, *Algorithmic Graph Theory and Perfect Graphs*, Academic Press, 1980. Reference [10] of
the paper.

**Statements.** Every split graph is chordal (p. 104 of the paper). A chordal graph with `n` vertices has
at most `n` maximal cliques (p. 105).

[`Chordal.lean`](Chordal.lean), [`External.Golumbic1980.isChordal_of_isSplit`](Chordal.lean#L23) and
[`External.Golumbic1980.card_maxClique_le`](Chordal.lean#L70). The second needs `n ≥ 1`: the empty set is a maximal clique
of the graph without vertices.

**Use.** Lemma 3.3, whose graphs are split graphs; Theorem 3.2 and Lemma 3.16, which count maximal
cliques.

**Proof.** Both by simplicial vertices
([`Basic/Chordal/Simplicial.lean`](../../Basic/Chordal/Simplicial.lean)): the removal of a simplicial
vertex removes at most one maximal clique. The book was not consulted.
