module

public import Peleg1989.External.Awerbuch1985.Partition
public import Peleg1989.Section2.Spanner

/-! # Section 2: sparse spanners for general graphs

Lemma 2.3, Theorem 2.4 and Corollaries 2.5 and 2.6: the existence of the partitions and of the
spanners. `Peleg1989.Section2.Algorithm` constructs them in polynomial time. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*} [Fintype V]

/-- **Lemma 2.3** (`lem:2.3`). For every `n`-vertex graph `G` and for every `1 < k < n` there exists
a `(log_k n)`-partition `P` with density `ρ(P) ≤ (k - 1) n`. -/
theorem lemma2_3 (G : SimpleGraph V) {k : ℝ} (hk : 1 < k) (hkn : k < Fintype.card V) :
    ∃ P, IsClusterPartition G (Real.logb k (Fintype.card V)) P ∧
      (density G P : ℝ) ≤ (k - 1) * Fintype.card V :=
  External.Awerbuch1985.exists_partition G hk hkn

/-- The step from a partition to a spanner: a graph with an `r`-partition `P` has a
`(4r + 1)`-spanner with at most `n + ρ(P)` edges, which are those of a shortest-paths tree of each
cluster and one edge between each two neighboring clusters. -/
theorem exists_spanner_of_partition (G : SimpleGraph V) {r : ℝ} {P : Finset (V × Finset V)}
    (hP : IsClusterPartition G r P) :
    ∃ G', IsSpanner G G' (4 * r + 1) ∧ G'.edgeSet.ncard ≤ Fintype.card V + density G P := by
  sorry

/-- **Theorem 2.4** (`thm:2.4`). For every `n`-vertex graph `G` and for every `1 < k < n`, there
exists a `(4 log_k n + 1)`-spanner with at most `k n` edges. -/
theorem theorem2_4 (G : SimpleGraph V) {k : ℝ} (hk : 1 < k) (hkn : k < Fintype.card V) :
    ∃ G', IsSpanner G G' (4 * Real.logb k (Fintype.card V) + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ k * Fintype.card V := by
  sorry

/-- **Corollary 2.5** (`cor:2.5`). For every `n`-vertex graph `G` there exists an
`O(log n)`-spanner with `O(n)` edges. -/
theorem corollary2_5 (G : SimpleGraph V) :
    ∃ G', IsSpanner G G' (4 * Real.logb 2 (Fintype.card V) + 1) ∧
      G'.edgeSet.ncard ≤ 2 * Fintype.card V := by
  sorry

/-- **Corollary 2.6** (`cor:2.6`). For every `n`-vertex graph `G` and for every fixed `r ≥ 1`, there
exists a `(4r + 1)`-spanner with `O(n^{1 + 1/r})` edges. The constant of the `O` is 1. -/
theorem corollary2_6 (G : SimpleGraph V) {r : ℝ} (hr : 1 ≤ r) :
    ∃ G', IsSpanner G G' (4 * r + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + 1 / r) := by
  sorry

end Peleg1989
