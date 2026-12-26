module

public import Peleg1989.Section2.Membership
public import Peleg1989.Section2.Reduction

/-! # Section 2: finding a sparsest spanner is NP-complete -/

@[expose] public section

namespace Peleg1989

/-- The spanner problem on a graph `G` with the vertices `0, …, n - 1`, given by any list `E` of its
edges. -/
theorem mem_spannerProblem_iff {n : ℕ} (G : SimpleGraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ SpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ G', IsSpanner G G' t ∧ G'.edgeSet.ncard ≤ m := by
  sorry

/-- **Theorem 2.2** (`thm:2.2`). The problem of determining, for a given graph `G = (V, E)` and two
integers `t, m ≥ 1`, whether `G` has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem theorem2_2 : NPComplete encInstance SpannerProblem := by
  sorry

/-- **Theorem 2.2** (`thm:2.2`), the case that its proof reduces to: the problem is NP-complete even
for fixed `t = 2`, and for connected graphs. -/
theorem theorem2_2_two :
    NPComplete encInstance {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} := by
  sorry

end Peleg1989
