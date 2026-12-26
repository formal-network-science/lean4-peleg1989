# Awerbuch 1985: partitions into clusters

B. Awerbuch, "Complexity of network synchronization", J. ACM 32 (1985), 804–823,
<https://doi.org/10.1145/4221.4227>. Reference [1] of the paper.

**Statement** (Lemma 2.3 of the paper, p. 102). For every `n`-vertex graph `G` and every
`1 < k < n` there is a `(log_k n)`-partition `P` of density `ρ(P) ≤ (k - 1) n`.

[`Partition.lean`](Partition.lean), `External.Awerbuch1985.exists_partition`. The partition and its
density are `IsClusterPartition` and `density` in
[`Basic/ClusterPartition.lean`](../../Basic/ClusterPartition.lean). The distance from a vertex to the
center of its cluster is measured inside the cluster, which the proof of Theorem 2.4 needs and which
is stronger than the distance in `G`.

**Use.** The proof of Theorem 2.4, and through it Corollaries 2.5 and 2.6. The paper also uses that the
partition can be constructed in polynomial time: `lemma2_3_polyTime`, in
[`Section2/Algorithm.lean`](../../Section2/Algorithm.lean).

**Proof.** Ball growing: around a remaining vertex, the ball grows in the graph of the remaining
vertices as long as each step multiplies its size by more than `k`. The last ball is a cluster, and
the pairs of neighboring clusters are charged to the cluster that is made first. The article was not
consulted. The proof does not use `k < n`.
