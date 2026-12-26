module

public import Peleg1989.Basic.Chordal.Cycle

/-! # Simplicial vertices of chordal graphs

A vertex is simplicial if its neighbors induce a clique. Dirac's theorem gives a simplicial vertex
in every chordal graph, hence in every graph `G.induce W` with `W` a nonempty finite set of vertices
of a chordal graph. The existence of these vertices characterizes the chordal graphs:
`isChordal_iff_forall_finite_exists_isClique`. -/

@[expose] public section

namespace Peleg1989

open SimpleGraph

variable {V : Type*}

/-- A vertex is simplicial if its neighbors induce a clique. -/
def IsSimplicial (G : SimpleGraph V) (v : V) : Prop := G.IsClique (G.neighborSet v)

/-- **Dirac's theorem**, with a prescribed vertex `u`. Let `W` be a finite set of vertices of a
chordal graph, and `u ∈ W` a vertex with a non-neighbor `w` in `W`. Then `W` contains a non-neighbor
`v ≠ u` of `u` whose neighbors in `W` induce a clique.

Proof: induction on the size of `W`. Let `C` be the component of `w` in the graph induced by the
non-neighbors of `u` in `W`, and `S` the set of the neighbors of `u` in `W` that have a neighbor in
`C`. The set `S` is a clique, because two nonadjacent vertices of `S` would form an induced cycle
of length at least 4 with `u` and a shortest path through the non-neighbors of `u`. The neighbors in
`W` of a vertex of `C` are in `C ∪ S`, so a vertex of `C` whose neighbors in `C ∪ S` induce a clique
is as required. Any vertex of `C` will do if `C ∪ S` is a clique. Otherwise the induction hypothesis
applies to `C ∪ S` and to a vertex `a` with a non-neighbor in it, chosen in `S` if possible: the
vertex that it gives is not adjacent to `a`, hence is not in `S`. -/
theorem exists_not_adj_isClique_inter_neighborSet {G : SimpleGraph V} (hG : IsChordal G)
    {W : Set V} (hW : W.Finite) {u w : V} (hu : u ∈ W) (hw : w ∈ W) (hwu : w ≠ u)
    (huw : ¬G.Adj u w) : ∃ v ∈ W, v ≠ u ∧ ¬G.Adj u v ∧ G.IsClique (W ∩ G.neighborSet v) := by
  induction hn : W.ncard using Nat.strong_induction_on generalizing W u w with
  | _ n ih =>
    subst hn
    let A : Set V := {z | z ∈ W ∧ z ≠ u ∧ ¬G.Adj u z}
    have hwA : w ∈ A := ⟨hw, hwu, huw⟩
    let C : Set V := {z | ∃ hz : z ∈ A, (G.induce A).Reachable ⟨w, hwA⟩ ⟨z, hz⟩}
    let S : Set V := {s | s ∈ W ∧ G.Adj u s ∧ ∃ c ∈ C, G.Adj s c}
    have hCA : C ⊆ A := fun z hz => hz.1
    have hwC : w ∈ C := ⟨hwA, Reachable.refl _⟩
    -- The neighbors in `W` of a vertex of `C` are in `C ∪ S`.
    have hN : ∀ c ∈ C, W ∩ G.neighborSet c ⊆ C ∪ S := by
      rintro c hc z ⟨hzW, hcz⟩
      rw [mem_neighborSet] at hcz
      by_cases huz : G.Adj u z
      · exact Or.inr ⟨hzW, huz, c, hc, hcz.symm⟩
      · have hzu : z ≠ u := by
          rintro rfl
          exact (hCA hc).2.2 hcz.symm
        have hzA : z ∈ A := ⟨hzW, hzu, huz⟩
        obtain ⟨hcA, hr⟩ := hc
        exact Or.inl ⟨hzA, hr.trans (Adj.reachable (by simpa using hcz))⟩
    -- The set `S` is a clique.
    have hS : G.IsClique S := by
      rintro x ⟨-, hux, c, hc, hxc⟩ y ⟨-, huy, d, hd, hyd⟩ hxy
      refine (hG.eq_or_adj_of_reachable hux huy (A := A) (fun z hz => hz.2) ?_).resolve_left hxy
      have h1 : (G.induce (A ∪ {x, y})).Reachable ⟨x, by simp⟩ ⟨c, Or.inl hc.1⟩ :=
        Adj.reachable (by simpa using hxc)
      have h2 : (G.induce (A ∪ {x, y})).Reachable ⟨c, Or.inl hc.1⟩ ⟨d, Or.inl hd.1⟩ :=
        (hc.2.symm.trans hd.2).map (G.induceHomOfLE Set.subset_union_left).toHom
      have h3 : (G.induce (A ∪ {x, y})).Reachable ⟨d, Or.inl hd.1⟩ ⟨y, by simp⟩ :=
        Adj.reachable (by simpa using hyd.symm)
      exact h1.trans (h2.trans h3)
    have hsub : C ∪ S ⊆ W := Set.union_subset (fun z hz => (hCA hz).1) fun z hz => hz.1
    have hlt : (C ∪ S).ncard < W.ncard := by
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).mpr ⟨u, hu, ?_⟩) hW
      rintro (h | h)
      · exact (hCA h).2.1 rfl
      · exact h.2.1.ne rfl
    -- It suffices to find a vertex of `C` whose neighbors in `C ∪ S` induce a clique.
    suffices h : ∃ v ∈ C, G.IsClique ((C ∪ S) ∩ G.neighborSet v) by
      obtain ⟨v, hv, hcl⟩ := h
      exact ⟨v, (hCA hv).1, (hCA hv).2.1, (hCA hv).2.2,
        hcl.subset (Set.subset_inter (hN v hv) Set.inter_subset_right)⟩
    by_cases h1 : ∃ a ∈ S, ∃ b ∈ C ∪ S, b ≠ a ∧ ¬G.Adj a b
    · obtain ⟨a, ha, b, hb, hba, hab⟩ := h1
      obtain ⟨v, hv, hva, hav, hcl⟩ := ih _ hlt (hW.subset hsub) (Or.inr ha) hb hba hab rfl
      exact ⟨v, hv.resolve_right fun hvS => hav (hS ha hvS hva.symm), hcl⟩
    · push Not at h1
      by_cases h2 : ∃ a ∈ C ∪ S, ∃ b ∈ C ∪ S, b ≠ a ∧ ¬G.Adj a b
      · obtain ⟨a, ha, b, hb, hba, hab⟩ := h2
        obtain ⟨v, hv, hva, hav, hcl⟩ := ih _ hlt (hW.subset hsub) ha hb hba hab rfl
        exact ⟨v, hv.resolve_right fun hvS => hav (h1 v hvS a ha hva.symm).symm, hcl⟩
      · push Not at h2
        exact ⟨w, hwC, fun x hx y hy hxy => h2 x hx.1 y hy.1 hxy.symm⟩

/-- **Dirac's theorem**, for the graph induced by a nonempty finite set `W` of vertices of a chordal
graph: some `v ∈ W` has neighbors in `W` that induce a clique. -/
theorem exists_isClique_inter_neighborSet {G : SimpleGraph V} (hG : IsChordal G) {W : Set V}
    (hW : W.Finite) (hne : W.Nonempty) : ∃ v ∈ W, G.IsClique (W ∩ G.neighborSet v) := by
  by_cases h : ∃ u ∈ W, ∃ w ∈ W, w ≠ u ∧ ¬G.Adj u w
  · obtain ⟨u, hu, w, hw, hwu, huw⟩ := h
    obtain ⟨v, hv, -, -, hcl⟩ := exists_not_adj_isClique_inter_neighborSet hG hW hu hw hwu huw
    exact ⟨v, hv, hcl⟩
  · push Not at h
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, hv, fun x hx y hy hxy => h x hx.1 y hy.1 hxy.symm⟩

/-- **Dirac's theorem**. Every chordal graph with at least one vertex has a simplicial vertex. -/
theorem exists_isSimplicial [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ v, IsSimplicial G v := by
  obtain ⟨v, -, hv⟩ := exists_isClique_inter_neighborSet hG Set.finite_univ Set.univ_nonempty
  exact ⟨v, by rwa [Set.univ_inter] at hv⟩

/-- **Dirac's theorem**, strong form. A chordal graph that is not complete has two distinct
nonadjacent simplicial vertices. -/
theorem exists_isSimplicial_isSimplicial [Finite V] {G : SimpleGraph V} (hG : IsChordal G)
    (h : G ≠ ⊤) : ∃ u v, u ≠ v ∧ ¬G.Adj u v ∧ IsSimplicial G u ∧ IsSimplicial G v := by
  have key : ∀ {a b : V}, b ≠ a → ¬G.Adj a b → ∃ v, v ≠ a ∧ ¬G.Adj a v ∧ IsSimplicial G v := by
    intro a b hba hab
    obtain ⟨v, -, h1, h2, h3⟩ := exists_not_adj_isClique_inter_neighborSet hG Set.finite_univ
      (Set.mem_univ a) (Set.mem_univ b) hba hab
    exact ⟨v, h1, h2, by rwa [Set.univ_inter] at h3⟩
  obtain ⟨a, b, hab, hadj⟩ := ne_top_iff_exists_not_adj.mp h
  obtain ⟨u, hua, hau, hu⟩ := key hab.symm hadj
  obtain ⟨v, hvu, huv, hv⟩ := key hua.symm fun h => hau h.symm
  exact ⟨u, v, hvu.symm, huv, hu, hv⟩

/-- An induced subgraph of a chordal graph is chordal. -/
theorem isChordal_induce {G : SimpleGraph V} (hG : IsChordal G) (s : Set V) :
    IsChordal (G.induce s) :=
  fun n hn => ⟨fun f => (hG n hn).false ((Embedding.induce s).comp f)⟩

/-- An induced cycle of length at least 4 has no vertex whose neighbors on the cycle induce a
clique. -/
theorem not_isClique_range_inter_neighborSet {G : SimpleGraph V} {n : ℕ} (hn : 4 ≤ n)
    (f : cycleGraph n ↪g G) (i : Fin n) :
    ¬G.IsClique (Set.range f ∩ G.neighborSet (f i)) := by
  intro h
  obtain ⟨j, k, hj, hk, hjk, hnot⟩ := exists_adj_adj_not_adj_cycleGraph hn i
  exact hnot (f.map_adj_iff.mp (h ⟨⟨j, rfl⟩, f.map_adj_iff.mpr hj⟩ ⟨⟨k, rfl⟩, f.map_adj_iff.mpr hk⟩
    (f.injective.ne hjk)))

/-- A graph is chordal exactly when every nonempty finite set `W` of vertices contains a vertex
whose neighbors in `W` induce a clique. -/
theorem isChordal_iff_forall_finite_exists_isClique {G : SimpleGraph V} :
    IsChordal G ↔
      ∀ W : Set V, W.Finite → W.Nonempty → ∃ v ∈ W, G.IsClique (W ∩ G.neighborSet v) := by
  refine ⟨fun hG W hW hne => exists_isClique_inter_neighborSet hG hW hne,
    fun h n hn => ⟨fun f => ?_⟩⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h (Set.range f) (Set.finite_range f) ⟨_, ⟨0, by omega⟩, rfl⟩
  exact not_isClique_range_inter_neighborSet hn f i hi

/-- A graph is chordal when it has a simplicial vertex whose removal leaves a chordal graph: a
simplicial vertex is on no induced cycle of length at least 4. -/
theorem isChordal_of_isSimplicial {G : SimpleGraph V} {v : V} (hv : IsSimplicial G v)
    (hG : IsChordal (G.induce {v}ᶜ)) : IsChordal G := by
  refine fun n hn => ⟨fun f => ?_⟩
  by_cases h : ∃ i, f i = v
  · obtain ⟨i, rfl⟩ := h
    exact not_isClique_range_inter_neighborSet hn f i (hv.subset Set.inter_subset_right)
  · push Not at h
    exact (hG n hn).false ⟨⟨fun i => ⟨f i, h i⟩,
      fun i j hij => f.injective (congrArg Subtype.val hij)⟩, f.map_adj_iff⟩

end Peleg1989
