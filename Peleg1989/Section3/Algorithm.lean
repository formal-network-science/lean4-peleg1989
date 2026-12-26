module

public import Peleg1989.Section3.FiveSpanner

/-! # Section 3: constructing the 5-spanner in polynomial time -/

@[expose] public section

namespace Peleg1989

/-- **Theorem 3.18** (`thm:3.18`), the construction: a polynomial-time algorithm computes, from a
chordal graph, the edges of a 5-spanner with at most `2n - 2` edges. -/
theorem theorem3_18_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧
      ∀ x : GraphData, IsChordal (graph x) →
        IsSpanner (graph x) (graph (x.1, f x)) 5 ∧
          (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} - 2 := by
  sorry

end Peleg1989
