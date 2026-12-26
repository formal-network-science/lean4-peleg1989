module

public import Peleg1989.Basic.Chordal.Simplicial

/-! # Maximal cliques and the removal of a simplicial vertex

For a set `W` of vertices of a graph `G`, `maxCliquesIn G W` is the collection of the maximal
cliques of the graph that `W` induces, as sets of vertices of `G`. If the neighbors in `W` of a
vertex `v ∈ W` form a clique `N`, the maximal cliques of `W` are `N ∪ {v}` and the maximal cliques
of `W \ {v}` other than `N`: `mem_maxCliquesIn_iff`. -/

@[expose] public section

namespace Peleg1989

open SimpleGraph

variable {V : Type*}

/-- The maximal cliques of the graph induced by a set `W` of vertices of `G`, as sets of vertices
of `G`. -/
def maxCliquesIn (G : SimpleGraph V) (W : Set V) : Set (Set V) :=
  {K | Maximal (fun K => K ⊆ W ∧ G.IsClique K) K}

/-- Membership in `maxCliquesIn G W`. -/
theorem mem_maxCliquesIn {G : SimpleGraph V} {W K : Set V} :
    K ∈ maxCliquesIn G W ↔ Maximal (fun K => K ⊆ W ∧ G.IsClique K) K := Iff.rfl

/-- The maximal cliques of the graph induced by all vertices are the maximal cliques of `G`. -/
theorem mem_maxCliquesIn_univ {G : SimpleGraph V} {K : Set V} :
    K ∈ maxCliquesIn G Set.univ ↔ Maximal G.IsClique K := by
  simp [maxCliquesIn]

/-- Every clique in a finite set `W` of vertices is contained in a maximal clique of the graph that
`W` induces. -/
theorem exists_subset_mem_maxCliquesIn {G : SimpleGraph V} {W K : Set V} (hW : W.Finite)
    (hKW : K ⊆ W) (hK : G.IsClique K) : ∃ L ∈ maxCliquesIn G W, K ⊆ L := by
  have hfin : {L | L ⊆ W ∧ G.IsClique L}.Finite := hW.finite_subsets.subset fun L hL => hL.1
  obtain ⟨L, hKL, hL⟩ := hfin.exists_le_maximal ⟨hKW, hK⟩
  exact ⟨L, hL, hKL⟩

/-- Every clique of a finite graph is contained in a maximal clique. -/
theorem exists_subset_maxClique [Finite V] {G : SimpleGraph V} {K : Set V} (hK : G.IsClique K) :
    ∃ L : MaxClique G, K ⊆ L.1 := by
  obtain ⟨L, hL, hKL⟩ := exists_subset_mem_maxCliquesIn Set.finite_univ K.subset_univ hK
  exact ⟨⟨L, mem_maxCliquesIn_univ.mp hL⟩, hKL⟩

/-- Every vertex of a finite graph is in a maximal clique. -/
theorem exists_maxClique_mem [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ K : MaxClique G, v ∈ K.1 := by
  obtain ⟨K, hK⟩ := exists_subset_maxClique (G := G) (isClique_singleton v)
  exact ⟨K, hK rfl⟩

/-- Every edge of a finite graph is in a maximal clique. -/
theorem exists_maxClique_mem_mem [Finite V] {G : SimpleGraph V} {v w : V} (h : G.Adj v w) :
    ∃ K : MaxClique G, v ∈ K.1 ∧ w ∈ K.1 := by
  obtain ⟨K, hK⟩ := exists_subset_maxClique (isClique_pair.mpr fun _ => h)
  exact ⟨K, hK (Set.mem_insert _ _), hK (Set.mem_insert_of_mem _ rfl)⟩

/-- **Removal of a simplicial vertex**. Let `v ∈ W` be a vertex whose neighbors in `W` form a
clique `N`. The maximal cliques of the graph induced by `W` are `N ∪ {v}` and the maximal cliques
other than `N` of the graph induced by `W \ {v}`. -/
theorem mem_maxCliquesIn_iff {G : SimpleGraph V} {W K : Set V} {v : V} (hv : v ∈ W)
    (hN : G.IsClique (W ∩ G.neighborSet v)) :
    K ∈ maxCliquesIn G W ↔ K = insert v (W ∩ G.neighborSet v) ∨
      (K ∈ maxCliquesIn G (W \ {v}) ∧ K ≠ W ∩ G.neighborSet v) := by
  -- The set `N ∪ {v}` is a clique, and it contains every clique of `W` that contains `v`.
  have hvN : v ∉ W ∩ G.neighborSet v := fun h => G.loopless.irrefl v h.2
  have hcl : insert v (W ∩ G.neighborSet v) ⊆ W ∧ G.IsClique (insert v (W ∩ G.neighborSet v)) :=
    ⟨Set.insert_subset hv Set.inter_subset_left, hN.insert fun _ hb _ => hb.2⟩
  have hle : ∀ L ⊆ W, G.IsClique L → v ∈ L → L ⊆ insert v (W ∩ G.neighborSet v) := by
    intro L hLW hL hvL x hx
    by_cases hxv : x = v
    · exact Or.inl hxv
    · exact Or.inr ⟨hLW hx, hL hvL hx (Ne.symm hxv)⟩
  have hsub : ∀ L ⊆ W, v ∉ L → L ⊆ W \ {v} := fun L hLW hvL x hx =>
    ⟨hLW hx, fun h => hvL (h ▸ hx)⟩
  rw [mem_maxCliquesIn, mem_maxCliquesIn]
  constructor
  · intro hK
    by_cases hvK : v ∈ K
    · exact Or.inl (hK.eq_of_subset hcl (hle K hK.prop.1 hK.prop.2 hvK))
    · refine Or.inr ⟨⟨⟨hsub K hK.prop.1 hvK, hK.prop.2⟩, fun L hL hKL =>
        hK.2 ⟨hL.1.trans Set.sdiff_subset, hL.2⟩ hKL⟩, ?_⟩
      rintro rfl
      exact hvK (hK.2 hcl (Set.subset_insert _ _) (Set.mem_insert _ _))
  · rintro (rfl | ⟨hK, hne⟩)
    · exact ⟨hcl, fun L hL hKL => hle L hL.1 hL.2 (hKL (Set.mem_insert _ _))⟩
    · refine ⟨⟨hK.prop.1.trans Set.sdiff_subset, hK.prop.2⟩, fun L hL hKL => ?_⟩
      by_cases hvL : v ∈ L
      · refine absurd (hK.eq_of_subset (t := W ∩ G.neighborSet v)
          ⟨hsub _ Set.inter_subset_left hvN, hN⟩ fun x hx => ?_) hne
        exact (hle L hL.1 hL.2 hvL (hKL hx)).resolve_left fun h => (hK.prop.1 hx).2 h
      · exact hK.2 ⟨hsub L hL.1 hvL, hL.2⟩ hKL

end Peleg1989
