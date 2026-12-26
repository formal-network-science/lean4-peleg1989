# Bollobás 1978: dense graphs of large girth

B. Bollobás, *Extremal Graph Theory*, Academic Press, 1978. Reference [3] of the paper.

**Statement** (Lemma 2.7 of the paper, p. 104). For every `r ≥ 1` there exist infinitely many
`n`-vertex graphs with girth `g ≥ r` and at least `¼ n^{1 + 1/r}` edges.

[`Girth.lean`](Girth.lean), [`External.Bollobas1978.exists_girth_ge`](Girth.lean#L76). The number `r` is real, there is
a graph for every large `n`, and it is connected, so that the graphs of Theorem 2.9 are connected as
the paper's definition of a spanner asks. The girth is Mathlib's `egirth`, infinite for a graph
without cycles.

**Use.** Theorem 2.9.

**Proof.** A graph that is maximal among those of girth at least `⌈r⌉` whose degrees are at most
`⌈n^{1/r}⌉`: its vertices of smaller degree lie in one ball, which has at most `n / 2` vertices for
large `n` ([`Basic/LargeGirth.lean`](../../Basic/LargeGirth.lean)). The book was not consulted.
