module

public import Peleg1989.Section3.Algorithm.Components
public import Peleg1989.Section3.Algorithm.PolyTime

/-! # Section 3: constructing the 5-spanner in polynomial time

The algorithm `ListConstruction.spannerEdges` follows the paper on lists of vertices and edges: for
each component, it builds a clique tree from an elimination order, computes the lengths `p(K)`, the
leaders and the suppliers from the multigraph `H`, and returns the edges `E_3 ∪ E_4`. -/

@[expose] public section

namespace Peleg1989

/-- **Theorem 3.18** (`thm:3.18.alg`), the construction: a polynomial-time algorithm computes, from
a chordal graph, the edges of a 5-spanner with at most `2n - 2` edges. -/
theorem theorem3_18_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧
      ∀ x : GraphData, IsChordal (graph x) →
        IsSpanner (graph x) (graph (x.1, f x)) 5 ∧
          (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} - 2 :=
  ⟨ListConstruction.spannerEdges, ListConstruction.polyTime_spannerEdges, fun _ hG =>
    ⟨ListConstruction.isSpanner_spannerEdges hG,
      ListConstruction.ncard_edgeSet_spannerEdges_le hG⟩⟩

end Peleg1989
