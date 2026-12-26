module

public import Peleg1989.Basic.Chordal.Defs
import Peleg1989.Basic.Chordal.MaxClique

/-! # Golumbic 1980: two facts on chordal graphs -/

@[expose] public section

namespace External.Golumbic1980

open Peleg1989

variable {V : Type*}

/-- Golumbic (*Algorithmic Graph Theory and Perfect Graphs*, 1980): split graphs are chordal.

Proof (not necessarily the source's): let the vertices be partitioned into a clique `X` and an
independent set `Y`. In the graph induced by a nonempty finite set `W` of vertices, the neighbors of
a vertex of `Y` are in the clique `X`, and if `W` has no vertex in `Y` then `W ⊆ X` is itself a
clique. So `W` contains a vertex whose neighbors in `W` induce a clique, which is a characterization
of the chordal graphs. -/
theorem isChordal_of_isSplit {G : SimpleGraph V} (hG : IsSplit G) : IsChordal G := by
  obtain ⟨X, Y, hXY, hX, hY⟩ := hG
  have hor : ∀ v, v ∈ X ∨ v ∈ Y := fun v => hXY.sup_eq_top.ge (Set.mem_univ v)
  refine isChordal_iff_forall_finite_exists_isClique.mpr fun W _ ⟨w, hw⟩ => ?_
  by_cases h : ∃ y ∈ W, y ∈ Y
  · obtain ⟨y, hyW, hy⟩ := h
    refine ⟨y, hyW, hX.subset fun x hx => (hor x).resolve_right fun hxY => ?_⟩
    exact hY hy hxY hx.2.ne hx.2
  · push Not at h
    exact ⟨w, hw, hX.subset fun x hx => (hor x).resolve_right (h x hx.1)⟩

/-- The graph induced by a finite set `W` of vertices of a chordal graph has at most `|W|` nonempty
maximal cliques: the removal of a vertex whose neighbors in `W` form a clique removes at most one of
them. -/
private theorem ncard_nonempty_maxCliquesIn_le {G : SimpleGraph V} (hG : IsChordal G) {W : Set V}
    (hW : W.Finite) : {K ∈ maxCliquesIn G W | K.Nonempty}.ncard ≤ W.ncard := by
  induction hn : W.ncard generalizing W with
  | zero =>
    rw [Set.ncard_eq_zero hW] at hn
    subst hn
    have h : {K ∈ maxCliquesIn G ∅ | K.Nonempty} = ∅ :=
      Set.eq_empty_of_forall_notMem fun K hK =>
        hK.2.ne_empty (Set.subset_empty_iff.mp hK.1.1.1)
    rw [h, Set.ncard_empty]
  | succ n ih =>
    obtain ⟨v, hv, hN⟩ := exists_isClique_inter_neighborSet hG hW
      (Set.nonempty_of_ncard_ne_zero (by omega))
    have hW' : (W \ {v}).Finite := hW.subset Set.sdiff_subset
    have hle := ih hW' (by rw [Set.ncard_sdiff_singleton_of_mem hv, hn, Nat.add_sub_cancel])
    have hfin : {K ∈ maxCliquesIn G (W \ {v}) | K.Nonempty}.Finite :=
      hW'.finite_subsets.subset fun K hK => hK.1.1.1
    calc {K ∈ maxCliquesIn G W | K.Nonempty}.ncard
        ≤ (insert (insert v (W ∩ G.neighborSet v))
            {K ∈ maxCliquesIn G (W \ {v}) | K.Nonempty}).ncard := by
          refine Set.ncard_le_ncard (fun K hK => ?_) (hfin.insert _)
          rcases (mem_maxCliquesIn_iff hv hN).mp hK.1 with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, hK.2⟩
      _ ≤ _ := Set.ncard_insert_le _ _
      _ ≤ n + 1 := Nat.add_le_add_right hle 1

/-- **The number of maximal cliques** (`ext:max-cliques`), Golumbic (1980). A chordal graph with
`n ≥ 1` vertices has at most `n` maximal cliques.

Proof (not necessarily the source's): remove a simplicial vertex `v`, which exists by Dirac's
theorem. Every maximal clique of `G` other than the closed neighborhood of `v` is a maximal clique
of `G - v`, and the bound follows by induction. -/
theorem card_maxClique_le [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsChordal G) :
    Nat.card (MaxClique G) ≤ Nat.card V := by
  have h := ncard_nonempty_maxCliquesIn_le hG Set.finite_univ
  rw [Set.ncard_univ] at h
  convert h using 1
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun K => ?_)
  rw [Set.mem_ofPred_eq, mem_maxCliquesIn_univ, iff_self_and]
  intro hK
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨L, hL⟩ := exists_maxClique_mem G v
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  exact hK.2 L.2.prop (Set.empty_subset _) hL

end External.Golumbic1980
