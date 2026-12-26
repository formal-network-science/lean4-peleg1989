# Peleg and Ullman 1987: 3-spanners of the hypercubes

D. Peleg and J. D. Ullman, "An optimal synchronizer for the hypercube", 6th ACM Symposium on Principles
of Distributed Computing (1987), 77–85, <https://doi.org/10.1145/41840.41847>; SIAM J. Comput. 18
(1989), 740–747, <https://doi.org/10.1137/0218050>. Reference [12] of the paper.

**Statement** (Lemma 2.10 of the paper, p. 104). For every `d ≥ 0` the `d`-dimensional cube has a
3-spanner with fewer than `7 · 2^d` edges.

[`Hypercube.lean`](Hypercube.lean), [`External.PelegUllman1987.exists_spanner_cube`](Hypercube.lean#L182). The 3-spanner is
stated as a subgraph in which a walk of at most three edges joins the ends of every edge of the cube.
[`lemma2_10`](../../Section2/Families.lean#L283), in [`Section2/Families.lean`](../../Section2/Families.lean), gives it as a 3-spanner in the
sense of the paper.

**Use.** Lemma 2.10, and the claim that the hypercubes have optimal spanners.

**Proof.** The cube is the box product of two cubes of about half the dimension, each with a dominating
set made from a Hamming code
([`Basic/InformationTheory/HammingCode.lean`](../../Basic/InformationTheory/HammingCode.lean)). The proof
gives at most `4 · 2^d` edges. By later accounts, W. Duckworth and M. Zito, "Sparse hypercube 3-spanners",
Discrete Appl. Math. 103 (2000), 289–295, <https://doi.org/10.1016/S0166-218X(99)00246-2>, have the same
bound, also with dominating sets, a method that P. Gregor attributes to Peleg and Ullman. Neither article was
consulted.
