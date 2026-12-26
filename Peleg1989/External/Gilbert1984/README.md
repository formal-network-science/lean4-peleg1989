# Gilbert, Rose and Edenbrandt 1984: separating cliques

J. R. Gilbert, D. J. Rose and A. Edenbrandt, "A separator theorem for chordal graphs", SIAM J. Algebraic
Discrete Methods 5 (1984), 306–313, <https://doi.org/10.1137/0605032>. Reference [9] of the paper.

**Statement** (Theorem 3.4 of the paper, p. 107). Every `n`-vertex chordal graph `G` contains a maximal
clique `C` such that, when the vertices of `C` are deleted, every connected component of the rest has
at most `n / 2` vertices.

[`Separator.lean`](Separator.lean), [`External.Gilbert1984.exists_separating_clique`](Separator.lean#L24).

**Use.** The partition algorithm of the 3-spanner, Lemma 3.5 and Theorem 3.7. The paper also mentions an
algorithm of the source that finds `C` in time `O(|E|)`, which no statement of the paper uses.

**Proof.** The maximal cliques that meet a connected set of vertices form a subtree of a clique tree,
and the Helly property of subtrees gives a maximal clique that meets every connected set of more than
`n / 2` vertices. The article was not consulted.
