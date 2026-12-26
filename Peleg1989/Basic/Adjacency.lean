module

public import Peleg1989.Basic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # Adjacency in a graph given by lists

The test that two vertices are adjacent in the graph with a given list of edges, and its polynomial
time. The algorithms of Sections 2 and 3 use it. -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- Two distinct vertices are adjacent when the list `E` has their pair, in either order. -/
def adj (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u, v) ∈ E) || decide ((v, u) ∈ E))

/-- The adjacency test holds for two distinct vertices whose pair is in the list, in either
order. -/
theorem adj_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    adj E u v = true ↔ u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) := by
  simp [adj]

/-- The adjacency test is symmetric. -/
theorem adj_comm (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  rw [Bool.eq_iff_iff, adj_iff, adj_iff, ne_comm, or_comm]

/-- Adjacency is decided in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_adj {γ : Type} {enc : γ ↪ List Bool} {E : γ → List (ℕ × ℕ)}
    {u v : γ → ℕ} (hE : ComputableInPolyTime E enc (encList (encProd encNat encNat)))
    (hu : ComputableInPolyTime u enc encNat) (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => adj (E x) (u x) (v x)) enc encBool := by
  unfold adj
  fun_prop

end Peleg1989
