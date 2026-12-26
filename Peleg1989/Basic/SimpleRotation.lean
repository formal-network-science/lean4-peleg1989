module

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentCounts

/-! # The number of edges of a simple graph with a rotation system of genus zero

A graph given by a list of vertices and a list of edges, without loops and without repeated edges,
that has a rotation system of numerical genus zero and at least 3 vertices has at most `3n - 6`
edges. The rotation system gives the faces as orbits of darts, and Euler's formula
`V + F = E + 2` in each component. A face of a component with at least 3 vertices has at least 3
darts, so `3F ≤ 2E` and `E ≤ 3V - 6` there. A component with 2 vertices has one edge. The bounds of
the components add up to the bound of the graph, which need not be connected. -/

@[expose] public section

namespace Peleg1989

open Cslib.Complexity.Graph Cslib.Complexity.Graph.RotationSystem
  Cslib.Complexity.Graph.RotationCertificate Finset

/-- The edge list of `H` is that of a simple graph: the ends of the edges are vertices of `H`, no
edge is a loop, and an edge with an orientation is determined by its two ends in order. -/
structure IsSimpleList (H : Cslib.Complexity.Graph) : Prop where
  /-- The ends of every edge are vertices. -/
  declared : ∀ v ∈ H.incidenceVertices, v ∈ H.vertices
  /-- No edge is a loop. -/
  loopless : ∀ d : Dart H, d.vertex ≠ d.reverse.vertex
  /-- No edge is repeated. -/
  dart_ext : ∀ d e : Dart H, d.vertex = e.vertex → d.reverse.vertex = e.reverse.vertex → d = e

namespace IsSimpleList

variable {H : Cslib.Complexity.Graph}

private theorem vertex_faceNext (r : RotationSystem H) (d : Dart H) :
    (r.faceNext d).vertex = d.reverse.vertex :=
  r.vertex_rotate_symm d.reverse

private theorem faceNext_ne (hH : IsSimpleList H) (r : RotationSystem H) (d : Dart H) :
    r.faceNext d ≠ d := fun h =>
  hH.loopless d ((congrArg Dart.vertex h).symm.trans (vertex_faceNext r d))

/-- A face with two darts is that of a component with one edge. -/
private theorem eq_or_eq_reverse_of_faceNext_faceNext (hH : IsSimpleList H) (r : RotationSystem H)
    {d : Dart H} (h : r.faceNext (r.faceNext d) = d) {e : Dart H}
    (he : SameComponent H d.vertex e.vertex) : e = d ∨ e = d.reverse := by
  have h1 : d.reverse = r.faceNext d := by
    refine hH.dart_ext _ _ (vertex_faceNext r d).symm ?_
    rw [Dart.reverse_reverse, ← vertex_faceNext r (r.faceNext d), h]
  have h2 : r.rotate d.reverse = d.reverse := by
    have h3 : r.rotate.symm d.reverse = d.reverse := h1.symm
    rw [← r.rotate.eq_symm_apply, h3]
  have h4 : r.rotate d = d := by
    have h3 : r.rotate.symm (r.faceNext d).reverse = d := h
    rw [← h1, Dart.reverse_reverse] at h3
    rw [← r.rotate.eq_symm_apply, h3]
  have key : (d = d ∨ d = d.reverse) = (e = d ∨ e = d.reverse) := by
    refine Dart.eq_of_sameComponent (fun a => a = d ∨ a = d.reverse) (fun a b hab => ?_)
      (fun a => ?_) he
    · have h5 : ∀ a b : Dart H, a.vertex = b.vertex → a = d ∨ a = d.reverse →
          b = d ∨ b = d.reverse := by
        rintro a b hab (rfl | rfl)
        · exact Or.inl (((r.sameCycle_iff _ _).mpr hab).eq_of_left h4).symm
        · exact Or.inr (((r.sameCycle_iff _ _).mpr hab).eq_of_left h2).symm
      exact propext ⟨h5 a b hab, h5 b a hab.symm⟩
    · refine propext ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl (Dart.reverse_reverse d)
      · rintro (h5 | h5)
        · exact Or.inr (by rw [← h5, Dart.reverse_reverse])
        · exact Or.inl (by rw [← Dart.reverse_reverse a, h5, Dart.reverse_reverse])
  exact key.mp (Or.inl rfl)

/-- A face of a component with at least 3 vertices does not have two darts. -/
private theorem faceNext_faceNext_ne (hH : IsSimpleList H) (r : RotationSystem H) {d a : Dart H}
    (h3 : 3 ≤ #(H.componentVertexSet d.vertex)) (ha : SameComponent H d.vertex a.vertex) :
    r.faceNext (r.faceNext a) ≠ a := by
  classical
  intro h
  have hsub : H.componentVertexSet d.vertex ⊆ {a.vertex, a.reverse.vertex} := by
    intro v hv
    have hv' := ha.symm.trans (Finset.mem_filter.mp hv).2
    obtain ⟨e, rfl⟩ := Dart.exists_of_sameComponent a v hv'
    rcases hH.eq_or_eq_reverse_of_faceNext_faceNext r h hv' with rfl | rfl <;> simp
  have := (card_le_card hsub).trans card_le_two
  omega

/-- The faces of a component with at least 3 vertices have at least 3 darts each, and the
component has two darts for each edge. -/
private theorem three_mul_card_faces_le (hH : IsSimpleList H) (r : RotationSystem H) {d : Dart H}
    (h3 : 3 ≤ #(H.componentVertexSet d.vertex)) :
    3 * #(r.componentFaceIndices d.vertex) ≤ 2 * #(H.componentEdgeSet d.vertex) := by
  classical
  let dart : Fin (2 * H.edges.length) × Fin 3 → Dart H :=
    fun p => (r.faceNext ^ (p.2 : ℕ)) ((Dart.indexEquiv H).symm p.1)
  have hcard : #(r.componentFaceIndices d.vertex ×ˢ (univ : Finset (Fin 3))) ≤
      #(H.componentEdgeSet d.vertex ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn dart ?_ ?_
    · rintro ⟨i, k⟩ hi
      have hc := (Finset.mem_filter.mp (mem_product.mp hi).1).2.1
      have hc' : SameComponent H d.vertex (dart (i, k)).vertex :=
        hc.trans (r.sameComponent_of_sameFace hH.declared
          (Equiv.Perm.sameCycle_pow_right.mpr (Equiv.Perm.SameCycle.refl _ _)))
      exact mem_product.mpr ⟨(mem_componentEdgeSet_iff _ hH.declared _ _).mpr
        ((mem_componentVertexSet_dart _ hH.declared (dart (i, k))).mpr hc'), mem_univ _⟩
    · rintro ⟨i, k⟩ hi ⟨j, l⟩ hj h
      obtain ⟨hci, hri⟩ := (Finset.mem_filter.mp (mem_product.mp hi).1).2
      obtain ⟨-, hrj⟩ := (Finset.mem_filter.mp (mem_product.mp hj).1).2
      have hij : (Dart.indexEquiv H).symm i = (Dart.indexEquiv H).symm j := by
        refine (r.existsUnique_faceRepresentative ((Dart.indexEquiv H).symm i)).unique
          ⟨.rfl, hri⟩ ⟨?_, hrj⟩
        have h1 : r.faceNext.SameCycle ((Dart.indexEquiv H).symm i) (dart (i, k)) :=
          Equiv.Perm.sameCycle_pow_right.mpr .rfl
        rw [h] at h1
        exact Equiv.Perm.sameCycle_pow_right.mp h1
      obtain rfl := (Dart.indexEquiv H).symm.injective hij
      have h1 := hH.faceNext_ne r ((Dart.indexEquiv H).symm i)
      have h2 := hH.faceNext_faceNext_ne r h3 hci
      have h4 : r.faceNext (r.faceNext ((Dart.indexEquiv H).symm i)) ≠
          r.faceNext ((Dart.indexEquiv H).symm i) := fun h => h1 (r.faceNext.injective h)
      refine Prod.ext rfl ?_
      fin_cases k <;> fin_cases l <;>
        simp only [dart, pow_zero, pow_one, pow_two, Equiv.Perm.mul_apply,
          Equiv.Perm.one_apply] at h ⊢ <;>
        first | exact absurd h ‹_› | exact absurd h.symm ‹_›
  simpa [card_product, mul_comm] using hcard

/-- A component with an edge, `V` vertices and `E` edges has `E ≤ 3V - 5`, and `E ≤ 3V - 6` if
`V ≥ 3`. -/
private theorem card_componentEdgeSet_le (hH : IsSimpleList H) {r : RotationSystem H}
    (hr : r.NumericalGenusZero) (d : Dart H) :
    #(H.componentEdgeSet d.vertex) + 5 ≤ 3 * #(H.componentVertexSet d.vertex) ∧
      (3 ≤ #(H.componentVertexSet d.vertex) →
        #(H.componentEdgeSet d.vertex) + 6 ≤ 3 * #(H.componentVertexSet d.vertex)) := by
  classical
  have hlarge (h3 : 3 ≤ #(H.componentVertexSet d.vertex)) :
      #(H.componentEdgeSet d.vertex) + 6 ≤ 3 * #(H.componentVertexSet d.vertex) := by
    have h1 := (r.numericalGenusZero_iff_component_cards hH.declared).mp hr d
    have h2 := hH.three_mul_card_faces_le r h3
    omega
  refine ⟨?_, hlarge⟩
  by_cases h3 : 3 ≤ #(H.componentVertexSet d.vertex)
  · have := hlarge h3
    omega
  have h2 : 2 ≤ #(H.componentVertexSet d.vertex) := by
    refine Finset.one_lt_card.mpr ⟨d.vertex, ?_, d.reverse.vertex, ?_, hH.loopless d⟩
    · exact (mem_componentVertexSet_dart _ hH.declared d).mpr (.refl (vertex_mem hH.declared d))
    · exact (mem_componentVertexSet_dart _ hH.declared d.reverse).mpr
        (sameComponent_reverse hH.declared d)
  have h2' : #(H.componentVertexSet d.vertex) = 2 := by omega
  have hE : #(H.componentEdgeSet d.vertex) ≤
      #((H.componentVertexSet d.vertex).powersetCard 2) := by
    refine card_le_card_of_injOn
      (fun i => {Dart.vertex (G := H) (i, false), Dart.vertex (G := H) (i, true)}) ?_ ?_
    · intro i hi
      refine Finset.mem_powersetCard.mpr ⟨?_, card_pair (hH.loopless (i, false))⟩
      exact insert_subset ((mem_componentEdgeSet_iff _ hH.declared i false).mp hi)
        (singleton_subset_iff.mpr ((mem_componentEdgeSet_iff _ hH.declared i true).mp hi))
    · intro i _ j _ hij
      beta_reduce at hij
      have hi := hH.loopless (i, false)
      change Dart.vertex (G := H) (i, false) ≠ Dart.vertex (G := H) (i, true) at hi
      have h1 : Dart.vertex (G := H) (i, false) ∈
          ({Dart.vertex (G := H) (j, false), Dart.vertex (G := H) (j, true)} : Finset ℕ) :=
        hij ▸ mem_insert_self _ _
      have h2 : Dart.vertex (G := H) (i, true) ∈
          ({Dart.vertex (G := H) (j, false), Dart.vertex (G := H) (j, true)} : Finset ℕ) :=
        hij ▸ mem_insert_of_mem (mem_singleton_self _)
      rw [mem_insert, mem_singleton] at h1 h2
      rcases h1 with h1 | h1
      · have h2 := h2.resolve_left fun h => hi (h1.trans h.symm)
        exact congrArg Prod.fst (hH.dart_ext (i, false) (j, false) h1 h2)
      · have h2 := h2.resolve_right fun h => hi (h1.trans h.symm)
        exact congrArg Prod.fst (hH.dart_ext (i, false) (j, true) h1 h2)
  rw [card_powersetCard, h2'] at hE
  rw [h2']
  norm_num at hE
  omega

/-- **Euler's bound.** A simple graph with `n ≥ 3` vertices that has a rotation system of genus zero
has at most `3n - 6` edges. The graph need not be connected. -/
theorem length_edges_add_six_le (hH : IsSimpleList H) {r : RotationSystem H}
    (hr : r.NumericalGenusZero) (h3 : 3 ≤ #H.vertices.toFinset) :
    H.edges.length + 6 ≤ 3 * #H.vertices.toFinset := by
  classical
  let c : Fin H.edges.length → Finset ℕ :=
    fun i => H.componentVertexSet (Dart.vertex (G := H) (i, false))
  have hc (i j : Fin H.edges.length) : c i = c j ↔
      SameComponent H (Dart.vertex (G := H) (j, false)) (Dart.vertex (G := H) (i, false)) := by
    constructor
    · intro h
      refine (mem_componentVertexSet_dart _ hH.declared (i, false)).mp ?_
      change _ ∈ c j
      rw [← h]
      exact (mem_componentVertexSet_dart _ hH.declared (i, false)).mpr
        (.refl (vertex_mem hH.declared (i, false)))
    · intro h
      ext v
      simp only [c, componentVertexSet, Finset.mem_filter]
      exact and_congr_right fun _ => ⟨h.trans, h.symm.trans⟩
  have hbound : ∀ A ∈ univ.image c, #{i | c i = A} + 5 ≤ 3 * #A ∧
      (3 ≤ #A → #{i | c i = A} + 6 ≤ 3 * #A) := by
    intro A hA
    obtain ⟨j, -, rfl⟩ := mem_image.mp hA
    have he : ({i | c i = c j} : Finset _) =
        H.componentEdgeSet (Dart.vertex (G := H) (j, false)) := by
      ext i
      simp only [componentEdgeSet, Finset.mem_filter, mem_univ, true_and, hc]
    rw [he]
    exact hH.card_componentEdgeSet_le hr (j, false)
  have hsum : H.edges.length = ∑ A ∈ univ.image c, #{i | c i = A} := by
    simpa using card_eq_sum_card_image c univ
  have hdisj : ((univ.image c : Finset (Finset ℕ)) : Set (Finset ℕ)).PairwiseDisjoint id := by
    intro A hA B hB hAB
    obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    refine Finset.disjoint_left.mpr fun v hv hw => hAB ((hc i j).mpr ?_)
    exact (Finset.mem_filter.mp hw).2.trans (Finset.mem_filter.mp hv).2.symm
  have hvert : ∑ A ∈ univ.image c, #A ≤ #H.vertices.toFinset := by
    refine (card_biUnion (t := id) hdisj).symm.trans_le ?_
    refine card_le_card (biUnion_subset.mpr fun A hA => ?_)
    obtain ⟨i, -, rfl⟩ := mem_image.mp hA
    exact Finset.filter_subset _ _
  have hall : ∑ A ∈ univ.image c, (#{i | c i = A} + 5) ≤ ∑ A ∈ univ.image c, 3 * #A :=
    sum_le_sum fun A hA => (hbound A hA).1
  rw [sum_add_distrib, ← hsum, ← mul_sum, sum_const, smul_eq_mul] at hall
  rcases Nat.lt_trichotomy #(univ.image c) 1 with h1 | h1 | h1
  · rw [Nat.lt_one_iff, card_eq_zero] at h1
    rw [h1, sum_empty] at hsum
    omega
  · obtain ⟨A, hA⟩ := card_eq_one.mp h1
    have hAb := hbound A (hA ▸ mem_singleton_self A)
    rw [hA, sum_singleton] at hsum hvert
    omega
  · omega

end IsSimpleList

end Peleg1989
