# Garey and Johnson 1979: Edge Dominating Set for bipartite graphs

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman, 1979. Reference [7] of the paper, which cites problem (GT2). An
article on the problem is M. Yannakakis and F. Gavril, "Edge dominating sets in graphs", SIAM J. Appl.
Math. 38 (1980), 364–372, <https://doi.org/10.1137/0138030>.

**Statement** (p. 101 of the paper). Whether a bipartite graph `H = (X, Y, A)` has an edge dominating
set of size at most `K`, for an integer `K ≥ 1`, is an NP-complete problem.

[`EdgeDominatingSet.lean`](EdgeDominatingSet.lean),
[`External.GareyJohnson1979.edgeDominatingSet_npComplete`](EdgeDominatingSet.lean#L543). An instance consists of the lists of the
vertices of `X`, of the vertices of `Y` and of the edges, and of `K`, with all numbers in binary.
NP-completeness is that of the Challenge: polynomial time on the multi-tape Turing machines of CSLib.

**Use.** The proofs of Theorem 2.2 and of its extension to directed graphs (p. 114).

**Proof.** A reduction from the satisfiability of formulas in conjunctive normal form, which is
NP-complete by the theorem of Cook and Levin in CSLib Frontier. Each variable, and each literal of
each clause, has a center with a leaf, so that an edge dominating set within the bound has exactly one
edge at each center. The book and the article were not consulted.
