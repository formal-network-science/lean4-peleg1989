module

public import Peleg1989.Basic.Chordal.MaxClique
public import Peleg1989.Basic.Chordal.Tree

/-! # The subtrees of a clique tree

In a clique tree of `G`, the maximal cliques that meet a connected set of vertices of `G` form a
subtree, as the maximal cliques that contain a single vertex do. -/

@[expose] public section

namespace Peleg1989

open SimpleGraph

variable {V : Type*} [Finite V] {G : SimpleGraph V} {T : SimpleGraph (MaxClique G)}

/-- In a clique tree of `G`, the maximal cliques that meet a set `X` of vertices induce a connected
graph if `X` does: the subtrees of two adjacent vertices have a common node. -/
theorem IsCliqueTree.preconnected_induce_inter (hT : IsCliqueTree G T) {X : Set V}
    (hX : (G.induce X).Preconnected) :
    (T.induce {K : MaxClique G | (K.1 ∩ X).Nonempty}).Preconnected := by
  -- Two cliques that contain a vertex of `X` are joined by a path of cliques that contain it.
  have hsame : ∀ (x : X) (K L : MaxClique G) (hK : x.1 ∈ K.1) (hL : x.1 ∈ L.1),
      (T.induce {K : MaxClique G | (K.1 ∩ X).Nonempty}).Reachable
        ⟨K, x, hK, x.2⟩ ⟨L, x, hL, x.2⟩ := by
    intro x K L hK hL
    exact ((hT.subtree x).connected.preconnected ⟨K, hK⟩ ⟨L, hL⟩).map
      (T.induceHomOfLE (s' := {K : MaxClique G | (K.1 ∩ X).Nonempty})
        fun M hM => ⟨x.1, hM, x.2⟩).toHom
  have key : ∀ (x y : X), (G.induce X).Walk x y → ∀ (K L : MaxClique G) (hK : x.1 ∈ K.1)
      (hL : y.1 ∈ L.1), (T.induce {K : MaxClique G | (K.1 ∩ X).Nonempty}).Reachable
        ⟨K, x, hK, x.2⟩ ⟨L, y, hL, y.2⟩ := by
    intro x y w
    induction w with
    | nil => exact hsame _
    | cons hadj _ ih =>
      intro K L hK hL
      obtain ⟨M, hxM, hyM⟩ := exists_maxClique_mem_mem (G := G) hadj
      exact (hsame _ K M hK hxM).trans (ih M L hyM hL)
  rintro ⟨K, x, hxK, hx⟩ ⟨L, y, hyL, hy⟩
  obtain ⟨w⟩ := hX ⟨x, hx⟩ ⟨y, hy⟩
  exact key _ _ w K L hxK hyL

end Peleg1989
