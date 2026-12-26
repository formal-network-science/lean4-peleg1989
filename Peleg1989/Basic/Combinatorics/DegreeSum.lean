module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card

/-! # The sum of the degrees, with `Set.ncard`

The degree sum formula and the bound that it gives for the number of edges of a graph of bounded
degree, for degrees and edges counted by `Set.ncard`. -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/-- The sum of the degrees of a finite graph is twice the number of its edges. -/
theorem sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet (G : SimpleGraph V) :
    ∑ v, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  rw [← coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact ncard_neighborSet G v

/-- A graph on `n` vertices with all degrees at most `Δ` has at most `Δ n / 2` edges. -/
theorem two_mul_ncard_edgeSet_le_of_ncard_neighborSet_le {G : SimpleGraph V} {Δ : ℕ}
    (h : ∀ v, (G.neighborSet v).ncard ≤ Δ) : 2 * G.edgeSet.ncard ≤ Δ * Fintype.card V := by
  rw [← sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet, mul_comm]
  simpa using Finset.sum_le_card_nsmul Finset.univ _ Δ fun v _ => h v

end SimpleGraph
