module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.Fintype.Lattice

/-! # Subtrees of a tree

A set `S` of nodes of a tree `T` is a subtree when the graph that it induces is connected. In a tree
with a root `r`, the top of a subtree is its node closest to `r`. The central fact is
`SimpleGraph.IsTree.mem_of_dist_le`: a subtree that meets `S` and does not start below the top of
`S` contains the top of `S`. It gives the Helly property of subtrees,
`SimpleGraph.IsTree.exists_forall_mem`. The last section adds a leaf to a tree.

The edges of a tree are bridges, and the first lemma holds for the bridges of any graph. -/

@[expose] public section

namespace SimpleGraph

variable {ι : Type*} {T : SimpleGraph ι}

/-! ### The two sides of a bridge -/

/-- The side of `t` when the edge between `t` and `p` is removed: the vertices joined to `t` by a
walk that does not use this edge. -/
def sideOf (T : SimpleGraph ι) (t p : ι) : Set ι :=
  {w | (T.deleteEdges {s(t, p)}).Reachable t w}

/-- A vertex is on its own side of an edge. -/
theorem self_mem_sideOf (t p : ι) : t ∈ T.sideOf t p := Reachable.refl t

/-- The two ends of a bridge are on different sides. -/
theorem IsBridge.notMem_sideOf {t p : ι} (h : T.IsBridge s(t, p)) : p ∉ T.sideOf t p := h

/-- The only edge that leads from the side of `t` to the other side of a bridge between `t` and `p`
is the bridge itself. -/
theorem IsBridge.eq_of_adj_of_mem_sideOf {t p x y : ι} (h : T.IsBridge s(t, p)) (hxy : T.Adj x y)
    (hx : x ∈ T.sideOf t p) (hy : y ∉ T.sideOf t p) : x = t ∧ y = p := by
  by_cases he : s(x, y) = s(t, p)
  · rcases Sym2.eq_iff.mp he with h' | ⟨rfl, rfl⟩
    · exact h'
    · exact absurd hx h.notMem_sideOf
  · refine absurd (Reachable.trans hx (Adj.reachable ?_)) hy
    rw [deleteEdges_adj]
    exact ⟨hxy, he⟩

/-- A connected set of vertices with vertices on both sides of a bridge contains both ends of the
bridge. -/
theorem IsBridge.mem_of_preconnected {t p x y : ι} {S : Set ι} (h : T.IsBridge s(t, p))
    (hS : (T.induce S).Preconnected) (hxS : x ∈ S) (hyS : y ∈ S) (hx : x ∈ T.sideOf t p)
    (hy : y ∉ T.sideOf t p) : t ∈ S ∧ p ∈ S := by
  obtain ⟨w⟩ := hS ⟨x, hxS⟩ ⟨y, hyS⟩
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (Subtype.val ⁻¹' T.sideOf t p) hx hy
  obtain ⟨h1, h2⟩ := h.eq_of_adj_of_mem_sideOf d.adj hd1 hd2
  exact ⟨h1 ▸ d.fst.2, h2 ▸ d.snd.2⟩

/-- A walk between the two sides of a bridge visits both ends of the bridge. -/
theorem IsBridge.mem_support {t p x y : ι} (h : T.IsBridge s(t, p)) (w : T.Walk x y)
    (hx : x ∈ T.sideOf t p) (hy : y ∉ T.sideOf t p) : t ∈ w.support ∧ p ∈ w.support := by
  obtain ⟨d, hd, hd1, hd2⟩ := w.exists_boundary_dart (T.sideOf t p) hx hy
  obtain ⟨h1, h2⟩ := h.eq_of_adj_of_mem_sideOf d.adj hd1 hd2
  exact ⟨h1 ▸ w.dart_fst_mem_support_of_mem_darts hd, h2 ▸ w.dart_snd_mem_support_of_mem_darts hd⟩

/-! ### Tops of subtrees and the Helly property -/

/-- A vertex `t ≠ r` of a connected graph has a neighbor that is closer to `r`. -/
theorem Connected.exists_adj_dist_lt (h : T.Connected) {r t : ι} (htr : t ≠ r) :
    ∃ p, T.Adj t p ∧ T.dist p r < T.dist t r := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist t r
  cases w with
  | nil => exact absurd rfl htr
  | cons hadj w =>
    refine ⟨_, hadj, ?_⟩
    have := dist_le w
    rw [Walk.length_cons] at hw
    omega

/-- Let `t` be a node of a tree with root `r`, and `p` a neighbor of `t` that is closer to `r`.
Every node `x` on the side of `t` is at distance `dist x t + dist t r` from `r`. -/
theorem IsTree.dist_eq_add_of_mem_sideOf (hT : T.IsTree) {r t p x : ι} (hadj : T.Adj t p)
    (hp : T.dist p r < T.dist t r) (hx : x ∈ T.sideOf t p) :
    T.dist x r = T.dist x t + T.dist t r := by
  classical
  have hb : T.IsBridge s(t, p) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hr : r ∉ T.sideOf t p := by
    intro hr
    obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist r p
    have ht := (hb.mem_support w hr hb.notMem_sideOf).1
    have h1 := dist_le (w.takeUntil t ht)
    have h2 := w.length_takeUntil_le_length ht
    rw [dist_comm] at h1 hw
    omega
  obtain ⟨w, hw⟩ := hT.connected.exists_walk_length_eq_dist x r
  have ht := (hb.mem_support w hx hr).1
  have h1 := dist_le (w.takeUntil t ht)
  have h2 := dist_le (w.dropUntil t ht)
  have h3 := congrArg Walk.length (w.take_spec ht)
  rw [Walk.length_append] at h3
  have h4 := hT.connected.dist_triangle (u := x) (v := t) (w := r)
  omega

/-- Let `S` and `S'` be two subtrees of a tree with root `r` that have a common node, and let `t` be
the top of `S`. If `S'` contains a node that is at least as close to `r` as `t` is, then `S'`
contains `t`. -/
theorem IsTree.mem_of_dist_le (hT : T.IsTree) {r t t' z : ι} {S S' : Set ι}
    (hS : (T.induce S).Preconnected) (hS' : (T.induce S').Preconnected) (ht : t ∈ S)
    (hmin : ∀ s ∈ S, T.dist t r ≤ T.dist s r) (hz : z ∈ S) (hz' : z ∈ S') (ht' : t' ∈ S')
    (hle : T.dist t' r ≤ T.dist t r) : t ∈ S' := by
  by_cases htr : t = r
  · have h0 : T.dist t' r = 0 := by simpa [htr] using hle
    rw [hT.connected.dist_eq_zero_iff] at h0
    rwa [htr, ← h0]
  obtain ⟨p, hadj, hp⟩ := hT.connected.exists_adj_dist_lt htr
  have hb : T.IsBridge s(t, p) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj
  have hpS : p ∉ S := fun h => (hmin p h).not_gt hp
  have hzt : z ∈ T.sideOf t p := by
    by_contra h
    exact hpS (hb.mem_of_preconnected hS ht hz (self_mem_sideOf t p) h).2
  by_cases h : t' ∈ T.sideOf t p
  · have h1 := hT.dist_eq_add_of_mem_sideOf hadj hp h
    have h2 : T.dist t' t = 0 := by omega
    rw [hT.connected.dist_eq_zero_iff] at h2
    rwa [← h2]
  · exact (hb.mem_of_preconnected hS' hz' ht' hzt h).1

/-- A nonempty set of vertices contains a vertex closest to `r`. -/
theorem exists_mem_forall_dist_le (T : SimpleGraph ι) (r : ι) {S : Set ι} (hS : S.Nonempty) :
    ∃ t ∈ S, ∀ s ∈ S, T.dist t r ≤ T.dist s r := by
  obtain ⟨t, ht, hmin⟩ := (InvImage.wf (fun s => T.dist s r) wellFounded_lt).has_min S hS
  exact ⟨t, ht, fun s hs => not_lt.mp (hmin s hs)⟩

/-- Among finitely many subtrees of a tree, one has a node that belongs to each of the others that
meets it: the top of a subtree whose top is farthest from the root. -/
theorem IsTree.exists_forall_mem_of_inter {κ : Type*} [Finite κ] [Nonempty κ] (hT : T.IsTree)
    (S : κ → Set ι) (hS : ∀ i, (T.induce (S i)).Preconnected) (hne : ∀ i, (S i).Nonempty) :
    ∃ i, ∃ t ∈ S i, ∀ j, (S i ∩ S j).Nonempty → t ∈ S j := by
  obtain ⟨r⟩ := hT.connected.nonempty
  choose top htop hmin using fun i => T.exists_mem_forall_dist_le r (hne i)
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => T.dist (top i) r
  exact ⟨i, top i, htop i, fun j ⟨_, hz, hz'⟩ =>
    hT.mem_of_dist_le (hS i) (hS j) (htop i) (hmin i) hz hz' (htop j) (hi j)⟩

/-- **The Helly property of subtrees**. Finitely many subtrees of a tree that meet two by two have a
common node. -/
theorem IsTree.exists_forall_mem {κ : Type*} [Finite κ] (hT : T.IsTree) (S : κ → Set ι)
    (hS : ∀ i, (T.induce (S i)).Preconnected) (hne : ∀ i j, (S i ∩ S j).Nonempty) :
    ∃ t, ∀ i, t ∈ S i := by
  cases isEmpty_or_nonempty κ
  · obtain ⟨r⟩ := hT.connected.nonempty
    exact ⟨r, isEmptyElim⟩
  · obtain ⟨i, t, -, ht⟩ := hT.exists_forall_mem_of_inter S hS fun i => (hne i i).left
    exact ⟨t, fun j => ht j (hne i j)⟩

/-! ### Adding a leaf -/

/-- The graph `T` with a new vertex `Sum.inr ()`, adjacent only to the vertex `i` of `T`. -/
def addLeaf (T : SimpleGraph ι) (i : ι) : SimpleGraph (ι ⊕ Unit) :=
  T.sum (⊥ : SimpleGraph Unit) ⊔ edge (.inl i) (.inr ())

/-- The vertices of `T` keep their adjacency when a leaf is added. -/
@[simp] theorem addLeaf_adj_inl_inl {i a b : ι} :
    (T.addLeaf i).Adj (.inl a) (.inl b) ↔ T.Adj a b := by
  simp [addLeaf, edge_adj]

/-- The new leaf is adjacent to the vertex to which it is attached. -/
theorem addLeaf_adj_inl_inr (i : ι) : (T.addLeaf i).Adj (.inl i) (.inr ()) := by
  simp [addLeaf, edge_adj]

/-- A tree with a new leaf is a tree. -/
theorem IsTree.addLeaf (hT : T.IsTree) (i : ι) : (T.addLeaf i).IsTree := by
  refine ⟨hT.connected.sum_sup_edge Connected.of_subsingleton,
    IsAcyclic.sup_edge_of_not_reachable (not_reachable_sum_inl_inr _ _) ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (a | a) (b | b) hab
  · -- A walk between `a` and `b` without the edge `ab` projects to such a walk of `T`.
    intro hr
    have hab' : T.Adj a b := by simpa using hab
    refine isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hab'
      (hr.map (G' := T.deleteEdges {s(a, b)}) ⟨Sum.elim id fun _ => i, ?_⟩)
    rintro (x | x) (y | y) hxy <;> simp_all [deleteEdges_adj]
  · simp at hab
  · simp at hab
  · simp at hab

/-- The image of a subtree of `T` remains a subtree when a leaf is added. -/
theorem connected_induce_addLeaf_image {i : ι} {S : Set ι} (hS : (T.induce S).Connected) :
    ((T.addLeaf i).induce (Sum.inl '' S)).Connected := by
  refine hS.map (H := (T.addLeaf i).induce (Sum.inl '' S))
    ⟨fun x => ⟨.inl x.1, x.1, x.2, rfl⟩, fun {x y} h => ?_⟩ ?_
  · simpa using h
  · rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- A subtree of `T` that contains the vertex `i` remains a subtree with a new leaf at `i`. -/
theorem connected_induce_addLeaf_insert {i : ι} {S : Set ι} (hS : (T.induce S).Connected)
    (hi : i ∈ S) : ((T.addLeaf i).induce (insert (.inr ()) (Sum.inl '' S))).Connected := by
  rw [Set.insert_eq]
  exact connected_induce_union (v := .inr ()) (w := .inl i) Preconnected.of_subsingleton
    (connected_induce_addLeaf_image hS).preconnected rfl ⟨i, hi, rfl⟩ (addLeaf_adj_inl_inr i).symm

end SimpleGraph
