module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Rooted trees

Paths of a tree `T` in terms of its distances. The vertex `b` is on the path from `a` to `c` when
`T.dist a b + T.dist b c = T.dist a c`; for a root `r`, the vertex `a` is an ancestor of `b` when
`T.dist r a + T.dist a b = T.dist r b`, and `T.dist r a` is the depth of `a`. The ancestors of a
vertex form a chain ordered by depth, any two vertices have a least common ancestor, which is on the
path between them, and a set of vertices that induces a connected subgraph contains the path between
any two of its members. -/

@[expose] public section

namespace Peleg1989.RootedTree

open SimpleGraph

variable {α : Type*} {T : SimpleGraph α} {r a b c d : α}

/-- In a tree, the length of a path is the distance between its ends. -/
theorem length_eq_dist (hT : T.IsTree) {p : T.Walk a b} (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨q, hq, hq'⟩ := hT.connected.exists_path_of_dist a b
  rw [(hT.existsUnique_path a b).unique hp hq, hq']

/-- In a tree, the vertex `c` is on the path from `a` to `b` if and only if its distances to `a` and
to `b` add up to the distance between `a` and `b`. -/
theorem mem_support_iff (hT : T.IsTree) {p : T.Walk a b} (hp : p.IsPath) :
    c ∈ p.support ↔ T.dist a c + T.dist c b = T.dist a b := by
  classical
  constructor
  · intro hc
    rw [← length_eq_dist hT hp, ← length_eq_dist hT (hp.takeUntil hc),
      ← length_eq_dist hT (hp.dropUntil hc), ← Walk.length_append, Walk.take_spec]
  · intro h
    obtain ⟨q₁, -, h₁⟩ := hT.connected.exists_path_of_dist a c
    obtain ⟨q₂, -, h₂⟩ := hT.connected.exists_path_of_dist c b
    have hq : (q₁.append q₂).IsPath :=
      (q₁.append q₂).isPath_of_length_eq_dist (by rw [Walk.length_append, h₁, h₂, h])
    rw [(hT.existsUnique_path a b).unique hp hq]
    simp

/-- The ancestor relation is transitive. -/
theorem ancestor_trans (hT : T.IsTree) (h₁ : T.dist r a + T.dist a b = T.dist r b)
    (h₂ : T.dist r b + T.dist b c = T.dist r c) : T.dist r a + T.dist a c = T.dist r c := by
  have h₃ := hT.connected.dist_triangle (u := a) (v := b) (w := c)
  have h₄ := hT.connected.dist_triangle (u := r) (v := a) (w := c)
  omega

/-- If `a` is an ancestor of `b` and `b` is an ancestor of `c`, then `b` is on the path from `a` to
`c`. -/
theorem between_of_ancestor (hT : T.IsTree) (h₁ : T.dist r a + T.dist a b = T.dist r b)
    (h₂ : T.dist r b + T.dist b c = T.dist r c) : T.dist a b + T.dist b c = T.dist a c := by
  have h₃ := ancestor_trans hT h₁ h₂
  omega

/-- A path that starts at an ancestor of its last vertex goes downward: each vertex `b` of the path
from the ancestor `a` of `c` to `c` is a descendant of `a` and an ancestor of `c`. -/
theorem ancestor_of_between (hT : T.IsTree) (h₁ : T.dist r a + T.dist a c = T.dist r c)
    (h₂ : T.dist a b + T.dist b c = T.dist a c) :
    T.dist r a + T.dist a b = T.dist r b ∧ T.dist r b + T.dist b c = T.dist r c := by
  have h₃ := hT.connected.dist_triangle (u := r) (v := a) (w := b)
  have h₄ := hT.connected.dist_triangle (u := r) (v := b) (w := c)
  omega

/-- An ancestor of `b` that is at least as deep as `b` is `b`. -/
theorem eq_of_ancestor (hT : T.IsTree) (h₁ : T.dist r a + T.dist a b = T.dist r b)
    (h₂ : T.dist r b ≤ T.dist r a) : a = b :=
  hT.connected.dist_eq_zero_iff.1 (by omega)

/-- The ancestors of a vertex form a chain, ordered by their depth. -/
theorem ancestor_chain (hT : T.IsTree) (ha : T.dist r a + T.dist a c = T.dist r c)
    (hb : T.dist r b + T.dist b c = T.dist r c) (hab : T.dist r a ≤ T.dist r b) :
    T.dist r a + T.dist a b = T.dist r b := by
  classical
  obtain ⟨p, hp, -⟩ := hT.connected.exists_path_of_dist r c
  have hb' := (mem_support_iff hT hp).2 hb
  have ha' := (mem_support_iff hT hp).2 ha
  rw [← Walk.take_spec p hb', Walk.mem_support_append_iff] at ha'
  rcases ha' with ha' | ha'
  · exact (mem_support_iff hT (hp.takeUntil hb')).1 ha'
  · have h₁ := (mem_support_iff hT (hp.dropUntil hb')).1 ha'
    have h₂ : T.dist b a = 0 := by omega
    rw [T.dist_comm (u := a), h₂, hT.connected.dist_eq_zero_iff.1 h₂, add_zero]

/-- Two vertices `a` and `b` have a least common ancestor, which is on the path from `a` to `b`: the
vertex of this path at the least depth. -/
theorem exists_common_ancestor (hT : T.IsTree) (r a b : α) :
    ∃ m, T.dist r m + T.dist m a = T.dist r a ∧ T.dist r m + T.dist m b = T.dist r b ∧
      T.dist a m + T.dist m b = T.dist a b := by
  classical
  obtain ⟨q, hq, -⟩ := hT.connected.exists_path_of_dist a b
  obtain ⟨m, hm, hmin⟩ := q.support.toFinset.exists_min_image (T.dist r) ⟨a, by simp⟩
  rw [List.mem_toFinset] at hm
  -- A path from `m` inside the path from `a` to `b` continues the path from `r` to `m`.
  have key : ∀ x (s : T.Walk m x), s.IsPath → s.support ⊆ q.support →
      T.dist r m + T.dist m x = T.dist r x := by
    intro x s hs hsq
    obtain ⟨p, hp, hp'⟩ := hT.connected.exists_path_of_dist r m
    have hps : (p.append s).IsPath := by
      rw [Walk.isPath_append]
      refine ⟨hp, hs.tail, fun y hy hys => ?_⟩
      have h₁ := (mem_support_iff hT hp).1 hy
      have h₂ := hmin y (List.mem_toFinset.2 (hsq (List.mem_of_mem_tail hys)))
      have h₃ := eq_of_ancestor hT h₁ h₂
      subst h₃
      have h₄ := hs.support_nodup
      rw [← Walk.cons_tail_support] at h₄
      exact (List.nodup_cons.1 h₄).1 hys
    rw [← length_eq_dist hT hps, Walk.length_append, hp', length_eq_dist hT hs]
  refine ⟨m, key a (q.takeUntil m hm).reverse (hq.takeUntil hm).reverse ?_,
    key b (q.dropUntil m hm) (hq.dropUntil hm) (q.support_dropUntil_subset_support hm),
    (mem_support_iff hT hq).1 hm⟩
  rw [Walk.support_reverse, List.reverse_subset]
  exact q.support_takeUntil_subset_support hm

/-- The subtree property: a set of vertices of a tree that induces a connected subgraph contains
every vertex on the path between two of its members. -/
theorem mem_of_between (hT : T.IsTree) {S : Set α} (hS : (T.induce S).Preconnected) (ha : a ∈ S)
    (hb : b ∈ S) (h : T.dist a c + T.dist c b = T.dist a b) : c ∈ S := by
  classical
  obtain ⟨p, hp⟩ := (hS ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  have hp' : (p.map (Embedding.induce S).toHom).IsPath := hp.map Subtype.val_injective
  have hc := (mem_support_iff hT hp').2 h
  rw [Walk.support_map, List.mem_map] at hc
  obtain ⟨x, -, rfl⟩ := hc
  exact x.2

/-- Cutting the edge `(a, b)` breaks a tree into two trees. A set that induces a connected subgraph
and has members in both contains `a` and `b`. -/
theorem mem_of_cut {S : Set α} (hS : (T.induce S).Preconnected) (hc : c ∈ S) (hd : d ∈ S)
    (h₁ : (T.deleteEdges {s(a, b)}).Reachable a c)
    (h₂ : ¬ (T.deleteEdges {s(a, b)}).Reachable a d) : a ∈ S ∧ b ∈ S := by
  classical
  obtain ⟨p⟩ := hS ⟨c, hc⟩ ⟨d, hd⟩
  have hp : ∀ x ∈ (p.map (Embedding.induce S).toHom).support, x ∈ S := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    exact y.2
  have he : s(a, b) ∈ (p.map (Embedding.induce S).toHom).edges := by
    by_contra he
    exact h₂ (h₁.trans ⟨(p.map (Embedding.induce S).toHom).toDeleteEdge _ he⟩)
  exact ⟨hp a (Walk.fst_mem_support_of_mem_edges _ he),
    hp b (Walk.snd_mem_support_of_mem_edges _ he)⟩

/-- The `i`-th vertex of a path of a tree is at distance `i` from its first vertex. -/
theorem dist_getVert (hT : T.IsTree) {p : T.Walk a b} (hp : p.IsPath) {i : ℕ}
    (hi : i ≤ p.length) : T.dist a (p.getVert i) = i := by
  rw [← length_eq_dist hT (hp.take i), Walk.take_length, min_eq_left hi]

/-- For `i ≤ j`, the `i`-th vertex of a path of a tree is on the path from its first vertex to its
`j`-th vertex. -/
theorem getVert_between (hT : T.IsTree) {p : T.Walk a b} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ p.length) :
    T.dist a (p.getVert i) + T.dist (p.getVert i) (p.getVert j) = T.dist a (p.getVert j) := by
  have h : ∀ k ≤ p.length, T.dist a (p.getVert k) + T.dist (p.getVert k) b = T.dist a b :=
    fun k _ => (mem_support_iff hT hp).1 (p.getVert_mem_support k)
  exact ancestor_chain hT (h i (hij.trans hj)) (h j hj)
    (by rw [dist_getVert hT hp (hij.trans hj), dist_getVert hT hp hj]; exact hij)

/-- Along a path of a tree from an ancestor `a` of `b` to `b`, the depth grows by 1 at each step,
and each vertex is an ancestor of the later ones. -/
theorem getVert_ancestor (hT : T.IsTree) (h : T.dist r a + T.dist a b = T.dist r b)
    {p : T.Walk a b} (hp : p.IsPath) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    T.dist r (p.getVert i) = T.dist r a + i ∧
      T.dist r (p.getVert i) + T.dist (p.getVert i) (p.getVert j) = T.dist r (p.getVert j) := by
  have key : ∀ k ≤ p.length, T.dist r (p.getVert k) = T.dist r a + k ∧
      T.dist r (p.getVert k) + T.dist (p.getVert k) b = T.dist r b := by
    intro k hk
    obtain ⟨h₁, h₂⟩ :=
      ancestor_of_between hT h ((mem_support_iff hT hp).1 (p.getVert_mem_support k))
    exact ⟨by rw [← h₁, dist_getVert hT hp hk], h₂⟩
  obtain ⟨h₁, h₂⟩ := key i (hij.trans hj)
  obtain ⟨h₃, h₄⟩ := key j hj
  exact ⟨h₁, ancestor_chain hT h₂ h₄ (by omega)⟩

end Peleg1989.RootedTree
