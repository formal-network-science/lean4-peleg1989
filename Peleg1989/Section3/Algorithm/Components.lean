module

public import Mathlib.Data.Set.Card.Arithmetic
public import Peleg1989.Section2.Spanner
public import Peleg1989.Section3.Algorithm.Leaders

/-! # Section 3: the components of the graph

If `G` is not connected, each component is considered separately: the union of the 5-spanners of the
components is a 5-spanner of the graph, and it has at most `2n - 2` edges. -/

@[expose] public section

namespace Peleg1989.ListConstruction

open Cslib.Complexity

variable {x : GraphData}

/-! ### The computed components are the components -/

/-- `component x v` lists the vertices that are joined to `v` by a path. -/
theorem mem_component_iff {u v : ℕ} (hv : v ∈ x.1) :
    u ∈ component x v ↔ ∃ hu : u ∈ x.1, (graph x).Reachable ⟨v, hv⟩ ⟨u, hu⟩ := by
  have key := Graph.RotationCertificate.componentBool_eq_true_iff (G := ⟨x.1, x.2⟩)
    (root := v) (v := u) hv
  simp only [Graph.RotationCertificate.componentBool, List.any_eq_true, decide_eq_true_eq,
    exists_eq_right] at key
  rw [component, List.mem_filter, decide_eq_true_eq, key, Graph.mem_distinctVertices, graph_eq]
  constructor
  · rintro ⟨-, _, hu, hvu⟩
    exact ⟨hu, hvu⟩
  · rintro ⟨hu, hvu⟩
    exact ⟨hu, hv, hu, hvu⟩

/-- A vertex is in its component. -/
theorem self_mem_component {v : ℕ} (hv : v ∈ x.1) : v ∈ component x v :=
  (mem_component_iff hv).2 ⟨hv, .rfl⟩

/-- The members of a component are vertices of the graph. -/
theorem subset_of_mem_component {u v : ℕ} (h : u ∈ component x v) : u ∈ x.1 :=
  Graph.mem_distinctVertices.1 (List.mem_filter.1 h).1

/-- A neighbor of a vertex of a component is in the component. -/
theorem mem_component_of_adj {r : ℕ} (hr : r ∈ x.1) {a b : {v // v ∈ x.1}}
    (ha : a.1 ∈ component x r) (hab : (graph x).Adj a b) : b.1 ∈ component x r := by
  obtain ⟨ha', hra⟩ := (mem_component_iff hr).1 ha
  exact (mem_component_iff hr).2 ⟨b.2, hra.trans hab.reachable⟩

/-- The graph on the vertices of a component is connected. -/
theorem connected_component {r : ℕ} (hr : r ∈ x.1) :
    (graph (component x r, x.2)).Connected := by
  have hwalk : ∀ (a b : {v // v ∈ x.1}) (_ : (graph x).Walk a b) (ha : a.1 ∈ component x r),
      ∃ hb : b.1 ∈ component x r,
        (graph (component x r, x.2)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
    intro a b p
    induction p with
    | nil => exact fun ha => ⟨ha, .rfl⟩
    | cons hac _ ih =>
      intro ha
      obtain ⟨hb, hreach⟩ := ih (mem_component_of_adj hr ha hac)
      exact ⟨hb, .trans (SimpleGraph.Adj.reachable
        (graph_adj_iff_adjB.2 (graph_adj_iff_adjB (X := x.1).1 hac))) hreach⟩
  have hself := self_mem_component hr
  have hroot (u : {v // v ∈ component x r}) :
      (graph (component x r, x.2)).Reachable ⟨r, hself⟩ u := by
    obtain ⟨hu, ⟨p⟩⟩ := (mem_component_iff hr).1 u.2
    exact (hwalk _ _ p hself).2
  have : Nonempty {v // v ∈ (component x r, x.2).1} := ⟨⟨r, hself⟩⟩
  exact ⟨fun u v => (hroot u).symm.trans (hroot v)⟩

/-- The representatives are vertices of the graph. -/
theorem mem_of_mem_representatives {r : ℕ} (hr : r ∈ representatives x) : r ∈ x.1 :=
  Graph.mem_distinctVertices.1 (List.mem_filter.1 hr).1

/-- Every vertex is in the component of a representative. -/
theorem exists_representative {u : ℕ} (hu : u ∈ x.1) :
    ∃ r ∈ representatives x, u ∈ component x r := by
  obtain ⟨hmem, hle⟩ := leastOf_spec (List.ne_nil_of_mem (self_mem_component hu))
  obtain ⟨hr, hur⟩ := (mem_component_iff hu).1 hmem
  refine ⟨_, List.mem_filter.2 ⟨Graph.mem_distinctVertices.2 hr, List.all_eq_true.2 fun v hv =>
    decide_eq_true (hle v ?_)⟩, (mem_component_iff hr).2 ⟨hu, hur.symm⟩⟩
  obtain ⟨hv', hrv⟩ := (mem_component_iff hr).1 hv
  exact (mem_component_iff hu).2 ⟨hv', hur.trans hrv⟩

/-- Different representatives have disjoint components. -/
theorem eq_of_mem_component {r s u : ℕ} (hr : r ∈ representatives x) (hs : s ∈ representatives x)
    (hur : u ∈ component x r) (hus : u ∈ component x s) : r = s := by
  have hr' := mem_of_mem_representatives hr
  have hs' := mem_of_mem_representatives hs
  obtain ⟨hu, hru⟩ := (mem_component_iff hr').1 hur
  obtain ⟨_, hsu⟩ := (mem_component_iff hs').1 hus
  have h₁ := List.all_eq_true.1 (List.mem_filter.1 hr).2 s
    ((mem_component_iff hr').2 ⟨hs', hru.trans hsu.symm⟩)
  have h₂ := List.all_eq_true.1 (List.mem_filter.1 hs).2 r
    ((mem_component_iff hs').2 ⟨hr', hsu.trans hru.symm⟩)
  exact le_antisymm (of_decide_eq_true h₁) (of_decide_eq_true h₂)

/-! ### The spanners of the components -/

/-- The computed edges of the component of `r`. -/
abbrev componentEdges (x : GraphData) (r : ℕ) : List (ℕ × ℕ) :=
  treeEdges (cliqueTree x.2 (component x r)) (component x r)

/-- The spanner of the component of `r`. -/
abbrev componentSpanner (x : GraphData) (r : ℕ) : SimpleGraph {v // v ∈ component x r} :=
  graph (component x r, componentEdges x r)

/-- The component of a representative is not empty. -/
theorem component_ne_nil {r : ℕ} (hr : r ∈ representatives x) : component x r ≠ [] :=
  List.ne_nil_of_mem (self_mem_component (mem_of_mem_representatives hr))

/-- The components of a chordal graph are chordal. -/
theorem isChordal_component (hG : IsChordal (graph x)) (r : ℕ) :
    IsChordal (graph (component x r, x.2)) :=
  isChordal_graph_of_subset (X := x.1) (fun _ => subset_of_mem_component) hG

/-- **Theorem 3.18** for the component of `r`. -/
theorem componentSpanner_spec (hG : IsChordal (graph x)) {r : ℕ} (hr : r ∈ representatives x) :
    IsSpanner (graph (component x r, x.2)) (componentSpanner x r) 5 ∧
      (componentSpanner x r).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ component x r} - 2 :=
  isSpanner_treeEdges (component_ne_nil hr) (isChordal_component hG r)
    (connected_component (mem_of_mem_representatives hr))

/-- The edges of the computed graph are those of the spanners of the components. -/
theorem graph_spannerEdges_adj (hG : IsChordal (graph x)) {u v : {v // v ∈ x.1}} :
    (graph (x.1, spannerEdges x)).Adj u v ↔ ∃ r ∈ representatives x,
      ∃ (hu : u.1 ∈ component x r) (hv : v.1 ∈ component x r),
        (componentSpanner x r).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
  have hmem {r : ℕ} (hr : r ∈ representatives x) {e : ℕ × ℕ} (he : e ∈ componentEdges x r) :
      e.1 ∈ component x r ∧ e.2 ∈ component x r :=
    mem_of_mem_treeEdges (isListTree_cliqueTree (isChordal_component hG r)) (component_ne_nil hr)
      (connected_component (mem_of_mem_representatives hr)) he
  rw [graph_adj]
  constructor
  · rintro ⟨hne, huv | huv⟩
    · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 huv
      exact ⟨r, hr, (hmem hr he).1, (hmem hr he).2, graph_adj.2 ⟨hne, .inl he⟩⟩
    · obtain ⟨r, hr, he⟩ := List.mem_flatMap.1 huv
      exact ⟨r, hr, (hmem hr he).2, (hmem hr he).1, graph_adj.2 ⟨hne, .inr he⟩⟩
  · rintro ⟨r, hr, hu, hv, hadj⟩
    obtain ⟨hne, he⟩ := graph_adj.1 hadj
    exact ⟨hne, he.imp (fun he => List.mem_flatMap.2 ⟨r, hr, he⟩)
      fun he => List.mem_flatMap.2 ⟨r, hr, he⟩⟩

/-- The inclusion of the spanner of a component into the computed graph. -/
def componentHom (hG : IsChordal (graph x)) {r : ℕ} (hr : r ∈ representatives x) :
    componentSpanner x r →g graph (x.1, spannerEdges x) where
  toFun v := ⟨v.1, subset_of_mem_component (x := x) v.2⟩
  map_rel' {u v} huv := (graph_spannerEdges_adj hG).2 ⟨r, hr, u.2, v.2, huv⟩

/-- The spanners of the components form a 5-spanner of the graph. -/
theorem isSpanner_spannerEdges (hG : IsChordal (graph x)) :
    IsSpanner (graph x) (graph (x.1, spannerEdges x)) 5 := by
  refine (lemma2_1 (fun u v huv => ?_) 5).2 fun u v huv => ?_
  · obtain ⟨r, hr, hu, hv, hadj⟩ := (graph_spannerEdges_adj hG).1 huv
    exact graph_adj_iff_adjB (X := x.1).2
      (graph_adj_iff_adjB (X := component x r).1 ((componentSpanner_spec hG hr).1.1 hadj))
  · obtain ⟨r, hr, hu⟩ := exists_representative u.2
    have hv := mem_component_of_adj (mem_of_mem_representatives hr) hu huv
    have hadj : (graph (component x r, x.2)).Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ :=
      graph_adj_iff_adjB.2 (graph_adj_iff_adjB (X := x.1).1 huv)
    obtain ⟨hreach, hdist⟩ := (componentSpanner_spec hG hr).1.2 _ _ hadj.reachable
    rw [SimpleGraph.dist_eq_one_iff_adj.2 hadj, Nat.cast_one, mul_one] at hdist
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    let q := p.map (componentHom hG hr)
    refine ⟨⟨q⟩, (Nat.cast_le.2 ((SimpleGraph.dist_le q).trans_eq ?_)).trans hdist⟩
    rw [SimpleGraph.Walk.length_map, hp]

/-- The computed graph has at most `2n - 2` edges. -/
theorem ncard_edgeSet_spannerEdges_le (hG : IsChordal (graph x)) :
    (graph (x.1, spannerEdges x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} - 2 := by
  classical
  set S := (representatives x).toFinset with hS
  have hmemS {r : ℕ} : r ∈ S ↔ r ∈ representatives x := List.mem_toFinset
  let f (r : ℕ) : Set (Sym2 {v // v ∈ x.1}) :=
    if hr : r ∈ representatives x then
      Sym2.map (componentHom hG hr) '' (componentSpanner x r).edgeSet else ∅
  have hsub : (graph (x.1, spannerEdges x)).edgeSet ⊆ ⋃ r ∈ S, f r := by
    intro e
    induction e with
    | h u v =>
      intro huv
      obtain ⟨r, hr, hu, hv, hadj⟩ := (graph_spannerEdges_adj hG).1 huv
      refine Set.mem_iUnion₂.2 ⟨r, hmemS.2 hr, ?_⟩
      simp only [f, hr, ↓reduceDIte]
      exact ⟨s(⟨u.1, hu⟩, ⟨v.1, hv⟩), hadj, rfl⟩
  have hf : ∀ r ∈ S, (f r).ncard ≤ 2 * ((component x r).toFinset.card - 1) := by
    intro r hr
    have hr := hmemS.1 hr
    simp only [f, hr, ↓reduceDIte]
    refine (Set.ncard_image_le (Set.toFinite _)).trans ((componentSpanner_spec hG hr).2.trans ?_)
    have : Nat.card {v // v ∈ component x r} = (component x r).toFinset.card :=
      Graph.natCard_vertexSubtype ⟨component x r, []⟩
    omega
  have hcard : ∑ r ∈ S, (component x r).toFinset.card ≤ Nat.card {v // v ∈ x.1} := by
    rw [← Finset.card_biUnion, Graph.natCard_vertexSubtype ⟨x.1, x.2⟩]
    · refine Finset.card_le_card fun u hu => ?_
      obtain ⟨r, -, hu⟩ := Finset.mem_biUnion.1 hu
      exact List.mem_toFinset.2 (subset_of_mem_component (List.mem_toFinset.1 hu))
    · intro r hr s hs hrs
      refine Finset.disjoint_left.2 fun u hur hus => hrs ?_
      exact eq_of_mem_component (hmemS.1 hr) (hmemS.1 hs) (List.mem_toFinset.1 hur)
        (List.mem_toFinset.1 hus)
  have hpos : ∀ r ∈ S, 1 ≤ (component x r).toFinset.card := fun r hr =>
    Finset.card_pos.2 ⟨r, List.mem_toFinset.2
      (self_mem_component (mem_of_mem_representatives (hmemS.1 hr)))⟩
  have hsum : ∑ r ∈ S, ((component x r).toFinset.card - 1) + S.card =
      ∑ r ∈ S, (component x r).toFinset.card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r hr => Nat.sub_add_cancel (hpos r hr)
  have hle : (graph (x.1, spannerEdges x)).edgeSet.ncard ≤
      2 * ∑ r ∈ S, ((component x r).toFinset.card - 1) := by
    rw [Finset.mul_sum]
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Finset.set_ncard_biUnion_le S f)).trans
      (Finset.sum_le_sum hf)
  rcases S.eq_empty_or_nonempty with hS0 | hS0
  · rw [hS0, Finset.sum_empty] at hle
    omega
  · have := hS0.card_pos
    omega

end Peleg1989.ListConstruction
