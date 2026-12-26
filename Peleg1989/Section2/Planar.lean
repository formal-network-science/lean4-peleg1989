module

public import Mathlib.Analysis.Complex.Basic
public import Peleg1989.Section2.Families

/-! # Section 2: planar graphs have optimal spanners -/

@[expose] public section

namespace Peleg1989

open Set in
/-- A graph is planar if it can be drawn in the plane without crossings: the vertices are distinct
points `x v`, each edge `e` is a simple curve `γ e` between its two endpoints, and no curve meets a
vertex or another curve except at common endpoints. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (x : V → ℂ) (γ : G.edgeSet → C(unitInterval, ℂ)), Function.Injective x ∧
    (∀ e, Function.Injective (γ e) ∧ ∃ u v, e.1 = s(u, v) ∧ γ e 0 = x u ∧ γ e 1 = x v) ∧
    (∀ e, ∀ s ∈ Ioo 0 1, γ e s ∉ range x) ∧
    ∀ e f, e ≠ f → ∀ s ∈ Ioo 0 1, ∀ s' ∈ Ioo 0 1, γ e s ≠ γ f s'

/-- A planar graph with `n ≥ 3` vertices has at most `3n - 6` edges, by Euler's formula. -/
theorem IsPlanar.ncard_edgeSet_le {n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsPlanar G)
    (hn : 3 ≤ n) : G.edgeSet.ncard ≤ 3 * n - 6 := by
  sorry

/-- **Section 2, planar graphs** (`text:2-planar`). The planar graphs are a class of graphs with
`O(|V|)` edges. -/
theorem planar_subset : {G : Σ n : ℕ, SimpleGraph (Fin n) | IsPlanar G.2} ⊆ linearFamily 3 := by
  sorry

end Peleg1989
