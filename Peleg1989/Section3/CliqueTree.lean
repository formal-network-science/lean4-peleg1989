module

public import Peleg1989.Basic.Chordal.MaxClique
public import Peleg1989.Basic.Chordal.Tree
public import Peleg1989.Basic.RootedTree
public import Peleg1989.External.Gavril1974.CliqueTree
public import Peleg1989.Section2.Spanner
public import Peleg1989.Section3.StarSpanner

/-! # Section 3: clique trees, leaders and suppliers

Theorem 3.8, Lemma 3.9, the auxiliary multigraph `H`, the leaders and the suppliers of the maximal
cliques, and Lemmas 3.10 to 3.15. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*} {G : SimpleGraph V}

/-- **Theorem 3.8** (`thm:3.8`). `G = (V, E)` is a chordal graph if and only if there exists an
unrooted, undirected tree `T` over the vertex set `𝒦(G)` such that for any vertex `v ∈ V` the set of
maximal cliques containing `v` induces a subtree of `T` (and not just a subforest). The subtrees
corresponding to distinct vertices `v, w ∈ V` intersect if and only if `v` and `w` are adjacent. -/
theorem theorem3_8 [Finite V] (G : SimpleGraph V) :
    (IsChordal G ↔ ∃ T, IsCliqueTree G T) ∧
      ∀ v w, v ≠ w → ((∃ K : MaxClique G, v ∈ K.1 ∧ w ∈ K.1) ↔ G.Adj v w) :=
  ⟨External.Gavril1974.isChordal_iff_exists_isCliqueTree G,
    fun _ _ h => External.Gavril1974.exists_mem_maxClique_iff G h⟩

/-- A maximal clique of a graph with at least one vertex is not empty. -/
theorem MaxClique.nonempty [Nonempty V] (K : MaxClique G) : K.1.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h' : ({v} : Set V) ⊆ K.1 := K.2.2 (y := {v}) (by simp) (by simp [h])
  simp [h] at h'

/-- Two distinct vertices of a maximal clique are adjacent. -/
theorem MaxClique.adj (K : MaxClique G) {v w : V} (hv : v ∈ K.1) (hw : w ∈ K.1) (h : v ≠ w) :
    G.Adj v w :=
  K.2.1 hv hw h

/-- If every vertex has the property `P` or the property `Q`, then a walk from a vertex with `P` to
a different vertex with `Q` contains an edge from a vertex with `P` to a vertex with `Q`. -/
private theorem exists_adj_of_walk {P Q : V → Prop} (hPQ : ∀ v, P v ∨ Q v) {u v : V}
    (p : G.Walk u v) (hu : P u) (hv : Q v) : u = v ∨ ∃ x y, G.Adj x y ∧ P x ∧ Q y := by
  induction p with
  | nil => exact .inl rfl
  | @cons a b c h p ih =>
    by_cases hb : Q b
    · exact .inr ⟨a, b, h, hu, hb⟩
    · rcases ih ((hPQ b).resolve_right hb) hv with rfl | h'
      · exact absurd hv hb
      · exact .inr h'

/-- **Lemma 3.9** (`lem:3.9`). Any two maximal cliques that are adjacent in the tree share a vertex.
The graph `G` is connected, as the paper assumes from there on.

In the proof, `T₁` is the set of the maximal cliques that can be reached from `K₁` in `T` without
the edge `(K₁, K₂)`, and `T₂` is its complement. If `K₃` is in `T₁`, then `v₄` belongs to `K₃` and to
a maximal clique `K₄` of `T₂`, and the path from `K₃` to `K₄` begins with the path from `K₃` through
`K₁` to `K₂`. The case of `K₃` in `T₂` is symmetric, with `v₃`. If `v₁ = v₂`, this vertex is in both
cliques. -/
theorem lemma3_9 [Finite V] (hc : G.Connected) {T : SimpleGraph (MaxClique G)}
    (hT : IsCliqueTree G T) {K₁ K₂ : MaxClique G} (h : T.Adj K₁ K₂) : (K₁.1 ∩ K₂.1).Nonempty := by
  have := hc.nonempty
  obtain ⟨v₁, hv₁⟩ := K₁.nonempty
  obtain ⟨v₂, hv₂⟩ := K₂.nonempty
  -- Break the tree `T` into two trees by cutting the edge `(K₁, K₂)`.
  have hb : T.IsBridge s(K₁, K₂) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT.isTree.isAcyclic h
  let T₁ : Set (MaxClique G) := T.sideOf K₁ K₂
  have hK₁ : K₁ ∈ T₁ := SimpleGraph.self_mem_sideOf K₁ K₂
  have hK₂ : K₂ ∉ T₁ := hb.notMem_sideOf
  -- A path from `v₁` to `v₂` contains an edge `(v₃, v₄)` between the two sides.
  obtain ⟨p⟩ := hc.preconnected v₁ v₂
  rcases exists_adj_of_walk (P := fun v => ∃ K ∈ T₁, v ∈ K.1) (Q := fun v => ∃ K ∉ T₁, v ∈ K.1)
    (fun v => by
      obtain ⟨K, hK⟩ := exists_maxClique_mem G v
      by_cases hKT : K ∈ T₁
      · exact .inl ⟨K, hKT, hK⟩
      · exact .inr ⟨K, hKT, hK⟩) p ⟨K₁, hK₁, hv₁⟩ ⟨K₂, hK₂, hv₂⟩ with
    rfl | ⟨v₃, v₄, hadj, ⟨K₅, hK₅, hv₃⟩, ⟨K₄, hK₄, hv₄⟩⟩
  · exact ⟨v₁, hv₁, hv₂⟩
  -- The edge belongs to a maximal clique `K₃`, on one of the two sides.
  obtain ⟨K₃, h₃, h₄⟩ := ((theorem3_8 G).2 v₃ v₄ hadj.ne).2 hadj
  by_cases hK₃ : K₃ ∈ T₁
  · exact ⟨v₄, hb.mem_of_preconnected (hT.subtree v₄).connected.preconnected h₄ hv₄ hK₃ hK₄⟩
  · exact ⟨v₃, hb.mem_of_preconnected (hT.subtree v₃).connected.preconnected hv₃ h₃ hK₅ hK₃⟩

/-- A clique tree of `G`, rooted at some arbitrary maximal clique `R`. -/
structure RootedCliqueTree (G : SimpleGraph V) where
  /-- The tree `T`. -/
  tree : SimpleGraph (MaxClique G)
  isCliqueTree : IsCliqueTree G tree
  /-- The root `R`. -/
  root : MaxClique G

namespace RootedCliqueTree

variable (T : RootedCliqueTree G)

/-- The depth `d(K)` of `K`: the distance from `R` to `K` in the tree. -/
noncomputable def depth (K : MaxClique G) : ℕ := T.tree.dist T.root K

/-- `K₁` is an ancestor of `K₂`: it is on the path from `R` to `K₂` in the tree. -/
def IsAncestor (K₁ K₂ : MaxClique G) : Prop :=
  ∃ p : T.tree.Walk T.root K₂, p.IsPath ∧ K₁ ∈ p.support

/-- `K₁` is a proper ancestor of `K₂`, and `K₂` a proper descendant of `K₁`. -/
def IsProperAncestor (K₁ K₂ : MaxClique G) : Prop := T.IsAncestor K₁ K₂ ∧ K₁ ≠ K₂

/-- The multigraph `H` contains an arc from `K₁` to `K₂` with label `v` if and only if `K₁` is a
proper ancestor of `K₂` and both contain the vertex `v`. -/
def Arc (v : V) (K₁ K₂ : MaxClique G) : Prop := T.IsProperAncestor K₁ K₂ ∧ v ∈ K₁.1 ∧ v ∈ K₂.1

/-- The directed graph under the multigraph `H`: the arcs of `H` without their labels. -/
def arcGraph : Digraph (MaxClique G) where
  Adj K₁ K₂ := ∃ v, T.Arc v K₁ K₂

/-- `p(K)`: the length of the shortest paths from `R` to `K` in `H`. It is 0 for `K = R`. -/
noncomputable def pathLength (K : MaxClique G) : ℕ := ddist T.arcGraph T.root K

/-- The set `A_f(K)` of the labeled arcs `(J, v)`, from `J` to `K` with label `v`, that occur as
final arcs in a shortest path from `R` to `K` in `H`. -/
def finalArcs (K : MaxClique G) : Set (MaxClique G × V) :=
  {a | T.Arc a.2 a.1 K ∧ ∃ n, HasWalk T.arcGraph n T.root a.1 ∧ n + 1 = T.pathLength K}

/-- The set `A_t(K)` of the arcs in `A_f(K)` whose tail has minimum depth. -/
def tailArcs (K : MaxClique G) : Set (MaxClique G × V) :=
  {a ∈ T.finalArcs K | ∀ b ∈ T.finalArcs K, T.depth a.1 ≤ T.depth b.1}

/-- `v` is the leader `v_K` of the maximal clique `K`: the lowest numbered vertex in `R` for `K =
R`, and otherwise the lowest vertex label of an arc of `A_t(K)`. The order of `V` is the numbering
of the vertices. -/
def IsLeader [LinearOrder V] (K : MaxClique G) (v : V) : Prop :=
  (K = T.root → IsLeast K.1 v) ∧ (K ≠ T.root → IsLeast (Prod.snd '' T.tailArcs K) v)

/-- `S` is the supplier `s(K)` of the maximal clique `K`: `R` for `K = R`, and otherwise the deepest
ancestor `K'` of `K` that satisfies `p(K') < p(K)`. -/
def IsSupplier (K S : MaxClique G) : Prop :=
  (K = T.root → S = T.root) ∧ (K ≠ T.root → T.IsAncestor S K ∧ T.pathLength S < T.pathLength K ∧
    ∀ K', T.IsAncestor K' K → T.pathLength K' < T.pathLength K → T.depth K' ≤ T.depth S)

/-- `K` is the shallowest maximal clique `C(w)` that contains `w`. -/
def IsShallowest (w : V) (K : MaxClique G) : Prop :=
  w ∈ K.1 ∧ ∀ K' : MaxClique G, w ∈ K'.1 → T.depth K ≤ T.depth K'

/-! ### Ancestors -/

/-- `K₁` is an ancestor of `K₂` if and only if the depth of `K₂` is the depth of `K₁` plus their
distance in the tree. -/
theorem isAncestor_iff {K₁ K₂ : MaxClique G} :
    T.IsAncestor K₁ K₂ ↔ T.depth K₁ + T.tree.dist K₁ K₂ = T.depth K₂ := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact (RootedTree.mem_support_iff T.isCliqueTree.isTree hp).1 h
  · intro h
    obtain ⟨p, hp, -⟩ := T.isCliqueTree.isTree.connected.exists_path_of_dist T.root K₂
    exact ⟨p, hp, (RootedTree.mem_support_iff T.isCliqueTree.isTree hp).2 h⟩

/-- The depth of the root is 0. -/
theorem depth_root : T.depth T.root = 0 := SimpleGraph.dist_self

/-- Every maximal clique is an ancestor of itself. -/
theorem isAncestor_refl (K : MaxClique G) : T.IsAncestor K K := T.isAncestor_iff.2 (by simp)

/-- The root is an ancestor of every maximal clique. -/
theorem root_isAncestor (K : MaxClique G) : T.IsAncestor T.root K :=
  T.isAncestor_iff.2 (by rw [depth_root, zero_add, depth])

variable {T}

/-- The ancestor relation is transitive. -/
theorem IsAncestor.trans {K₁ K₂ K₃ : MaxClique G} (h₁ : T.IsAncestor K₁ K₂)
    (h₂ : T.IsAncestor K₂ K₃) : T.IsAncestor K₁ K₃ :=
  T.isAncestor_iff.2 (RootedTree.ancestor_trans T.isCliqueTree.isTree (T.isAncestor_iff.1 h₁)
    (T.isAncestor_iff.1 h₂))

/-- An ancestor of `K₂` that is at least as deep as `K₂` is `K₂`. -/
theorem IsAncestor.eq_of_depth_le {K₁ K₂ : MaxClique G} (h : T.IsAncestor K₁ K₂)
    (hd : T.depth K₂ ≤ T.depth K₁) : K₁ = K₂ :=
  RootedTree.eq_of_ancestor T.isCliqueTree.isTree (T.isAncestor_iff.1 h) hd

/-- An ancestor of `K₂` is at most as deep as `K₂`. -/
theorem IsAncestor.depth_le {K₁ K₂ : MaxClique G} (h : T.IsAncestor K₁ K₂) :
    T.depth K₁ ≤ T.depth K₂ := by
  have := T.isAncestor_iff.1 h
  omega

/-- A proper ancestor of `K₂` is shallower than `K₂`. -/
theorem IsProperAncestor.depth_lt {K₁ K₂ : MaxClique G} (h : T.IsProperAncestor K₁ K₂) :
    T.depth K₁ < T.depth K₂ :=
  lt_of_not_ge fun hd => h.2 (h.1.eq_of_depth_le hd)

/-- The ancestors of a maximal clique form a chain, ordered by their depth. -/
theorem IsAncestor.chain {K₁ K₂ K : MaxClique G} (h₁ : T.IsAncestor K₁ K) (h₂ : T.IsAncestor K₂ K)
    (hd : T.depth K₁ ≤ T.depth K₂) : T.IsAncestor K₁ K₂ :=
  T.isAncestor_iff.2 (RootedTree.ancestor_chain T.isCliqueTree.isTree (T.isAncestor_iff.1 h₁)
    (T.isAncestor_iff.1 h₂) hd)

/-- Two maximal cliques that are ancestors of each other are equal. -/
theorem IsAncestor.antisymm {K₁ K₂ : MaxClique G} (h₁ : T.IsAncestor K₁ K₂)
    (h₂ : T.IsAncestor K₂ K₁) : K₁ = K₂ :=
  h₁.eq_of_depth_le h₂.depth_le

/-- An ancestor of the root is the root. -/
theorem IsAncestor.eq_root {K : MaxClique G} (h : T.IsAncestor K T.root) : K = T.root :=
  h.antisymm (T.root_isAncestor K)

/-- A maximal clique with a proper ancestor is not the root. -/
theorem IsProperAncestor.ne_root {K₁ K₂ : MaxClique G} (h : T.IsProperAncestor K₁ K₂) :
    K₂ ≠ T.root := by
  rintro rfl
  exact h.2 h.1.eq_root

/-- The subtree property of Theorem 3.8 along a path that goes down the tree: a vertex that belongs
to `K₁` and to `K₂` belongs to every maximal clique `K` between them. -/
theorem IsAncestor.mem_of_mem {K₁ K K₂ : MaxClique G} {v : V} (h₁ : T.IsAncestor K₁ K)
    (h₂ : T.IsAncestor K K₂) (hv₁ : v ∈ K₁.1) (hv₂ : v ∈ K₂.1) : v ∈ K.1 :=
  RootedTree.mem_of_between T.isCliqueTree.isTree
    (T.isCliqueTree.subtree v).connected.preconnected (S := {K | v ∈ K.1}) hv₁ hv₂
    (RootedTree.between_of_ancestor T.isCliqueTree.isTree (T.isAncestor_iff.1 h₁)
      (T.isAncestor_iff.1 h₂))

variable (T)

/-- Two maximal cliques that contain `w` have a common ancestor that contains `w`, by the subtree
property of Theorem 3.8: their least common ancestor, which is on the path between them. -/
theorem exists_common_ancestor_mem {w : V} {K₁ K₂ : MaxClique G} (h₁ : w ∈ K₁.1)
    (h₂ : w ∈ K₂.1) : ∃ K, T.IsAncestor K K₁ ∧ T.IsAncestor K K₂ ∧ w ∈ K.1 := by
  obtain ⟨K, hK₁, hK₂, hK⟩ :=
    RootedTree.exists_common_ancestor T.isCliqueTree.isTree T.root K₁ K₂
  exact ⟨K, T.isAncestor_iff.2 hK₁, T.isAncestor_iff.2 hK₂,
    RootedTree.mem_of_between T.isCliqueTree.isTree
      (T.isCliqueTree.subtree w).connected.preconnected (S := {K | w ∈ K.1}) h₁ h₂ hK⟩

/-! ### The length of the shortest paths of `H` -/

/-- A walk of `n + 1` arcs is a walk of `n` arcs followed by its final arc. -/
private theorem hasWalk_succ_right_iff {α : Type*} {D : Digraph α} {n : ℕ} {u v : α} :
    HasWalk D (n + 1) u v ↔ ∃ w, HasWalk D n u w ∧ D.Adj w v := by
  induction n generalizing u with
  | zero => simp [HasWalk]
  | succ n ih =>
    rw [HasWalk]
    simp only [ih]
    constructor
    · rintro ⟨w, hw, x, hx, hxv⟩
      exact ⟨x, ⟨w, hw, hx⟩, hxv⟩
    · rintro ⟨x, ⟨w, hw, hx⟩, hxv⟩
      exact ⟨w, hw, x, hx, hxv⟩

/-- `p(R) = 0`. -/
theorem pathLength_root : T.pathLength T.root = 0 :=
  Nat.le_zero.1 (ddist_le (D := T.arcGraph) (n := 0) rfl)

variable {T}

/-- An arc of `H` that follows a path of `n` arcs from `R` bounds `p` at its head. -/
theorem pathLength_le_of_arc {n : ℕ} {v : V} {J K : MaxClique G}
    (hJ : HasWalk T.arcGraph n T.root J) (h : T.Arc v J K) : T.pathLength K ≤ n + 1 :=
  ddist_le (hasWalk_succ_right_iff.2 ⟨J, hJ, v, h⟩)

variable (T)

/-! ### The definitions make sense -/

/-- In a connected graph there is a path from `R` to every maximal clique in `H`. -/
theorem reaches_root [Finite V] (hc : G.Connected) (K : MaxClique G) :
    Reaches T.arcGraph T.root K := by
  obtain ⟨p, hp, -⟩ := T.isCliqueTree.isTree.connected.exists_path_of_dist T.root K
  -- By Lemma 3.9 there is an arc from each node of the path in the tree to the next.
  have key : ∀ i ≤ p.length, HasWalk T.arcGraph i T.root (p.getVert i) := by
    intro i
    induction i with
    | zero => intro _; rw [SimpleGraph.Walk.getVert_zero]; rfl
    | succ i ih =>
      intro hi
      have hadj := p.adj_getVert_succ (i := i) (by omega)
      obtain ⟨v, hv, hv'⟩ := lemma3_9 hc T.isCliqueTree hadj
      exact hasWalk_succ_right_iff.2 ⟨_, ih (by omega), v, ⟨T.isAncestor_iff.2
        (RootedTree.getVert_between T.isCliqueTree.isTree hp (Nat.le_succ i) hi), hadj.ne⟩, hv, hv'⟩
  exact ⟨p.length, by simpa using key p.length le_rfl⟩

/-- There is a path of `p(K)` arcs from `R` to `K` in `H`. -/
theorem hasWalk_pathLength [Finite V] (hc : G.Connected) (K : MaxClique G) :
    HasWalk T.arcGraph (T.pathLength K) T.root K :=
  hasWalk_ddist (T.reaches_root hc K)

/-- `p(K) > 0` for every maximal clique `K ≠ R` of a connected graph. -/
theorem pathLength_pos [Finite V] (hc : G.Connected) {K : MaxClique G} (hK : K ≠ T.root) :
    0 < T.pathLength K := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  have := T.hasWalk_pathLength hc K
  rw [h] at this
  exact hK this.symm

/-- `p(K) ≤ p(J) + 1` for every arc of `H` from `J` to `K`. -/
theorem pathLength_le_succ [Finite V] (hc : G.Connected) {v : V} {J K : MaxClique G}
    (h : T.Arc v J K) : T.pathLength K ≤ T.pathLength J + 1 :=
  pathLength_le_of_arc (T.hasWalk_pathLength hc J) h

/-- Every maximal clique of a connected graph has exactly one leader. -/
theorem existsUnique_isLeader [Finite V] [LinearOrder V] (hc : G.Connected) (K : MaxClique G) :
    ∃! v, T.IsLeader K v := by
  have := hc.nonempty
  have exists_least : ∀ S : Set V, S.Nonempty → ∃ v, IsLeast S v := fun S hS => by
    obtain ⟨v, hv, h⟩ := S.toFinite.exists_minimal hS
    exact ⟨v, hv, fun w hw => (le_total v w).elim id (h hw)⟩
  by_cases hK : K = T.root
  · obtain ⟨v, hv⟩ := exists_least _ K.nonempty
    exact ⟨v, ⟨fun _ => hv, fun h => absurd hK h⟩, fun w hw => (hw.1 hK).unique hv⟩
  · -- The final arc of a shortest path from `R` to `K` is in `A_f(K)`.
    have hf : (T.finalArcs K).Nonempty := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (T.pathLength_pos hc hK).ne'
      have h := T.hasWalk_pathLength hc K
      rw [hn] at h
      obtain ⟨J, hJ, v, hv⟩ := hasWalk_succ_right_iff.1 h
      exact ⟨(J, v), hv, n, hJ, hn.symm⟩
    obtain ⟨a, ha, hmin⟩ := (T.finalArcs K).toFinite.exists_minimalFor (fun a => T.depth a.1) _ hf
    obtain ⟨v, hv⟩ := exists_least (Prod.snd '' T.tailArcs K) ⟨a.2, a, ⟨ha, fun b hb =>
      (le_total (T.depth a.1) (T.depth b.1)).elim id (hmin hb)⟩, rfl⟩
    exact ⟨v, ⟨fun h => absurd h hK, fun _ => hv⟩, fun w hw => (hw.2 hK).unique hv⟩

/-- Every maximal clique of a connected graph has exactly one supplier. -/
theorem existsUnique_isSupplier [Finite V] (hc : G.Connected) (K : MaxClique G) :
    ∃! S, T.IsSupplier K S := by
  by_cases hK : K = T.root
  · exact ⟨T.root, ⟨fun _ => rfl, fun h => absurd hK h⟩, fun S hS => hS.1 hK⟩
  · -- The root is an ancestor of `K` with `p(R) = 0 < p(K)`.
    obtain ⟨S, hS, hmax⟩ := Set.exists_max_image
      {K' | T.IsAncestor K' K ∧ T.pathLength K' < T.pathLength K} T.depth (Set.toFinite _)
      ⟨T.root, T.root_isAncestor K, by rw [pathLength_root]; exact T.pathLength_pos hc hK⟩
    refine ⟨S, ⟨fun h => absurd h hK, fun _ => ⟨hS.1, hS.2, fun K' h h' => hmax K' ⟨h, h'⟩⟩⟩,
      fun S' hS' => ?_⟩
    obtain ⟨h₁, h₂, h₃⟩ := hS'.2 hK
    exact (h₁.chain hS.1 (hmax S' ⟨h₁, h₂⟩)).eq_of_depth_le (h₃ S hS.1 hS.2)

variable {T}

/-- The supplier of `K` is an ancestor of `K`. -/
theorem IsSupplier.isAncestor {K S : MaxClique G} (h : T.IsSupplier K S) : T.IsAncestor S K := by
  by_cases hK : K = T.root
  · rw [h.1 hK]
    exact T.root_isAncestor K
  · exact (h.2 hK).1

/-- The supplier of `K` is a proper ancestor of `K`, when `K` is not the root. -/
theorem IsSupplier.isProperAncestor {K S : MaxClique G} (h : T.IsSupplier K S)
    (hK : K ≠ T.root) : T.IsProperAncestor S K :=
  ⟨h.isAncestor, by rintro rfl; exact lt_irrefl _ (h.2 hK).2.1⟩

/-- A maximal clique has at most one supplier. -/
theorem IsSupplier.unique {K S S' : MaxClique G} (h : T.IsSupplier K S)
    (h' : T.IsSupplier K S') : S = S' := by
  by_cases hK : K = T.root
  · rw [h.1 hK, h'.1 hK]
  · obtain ⟨h₁, h₂, h₃⟩ := h.2 hK
    obtain ⟨h₁', h₂', h₃'⟩ := h'.2 hK
    exact (h₁.chain h₁' (h₃' S h₁ h₂)).eq_of_depth_le (h₃ S' h₁' h₂')

/-- A maximal clique has at most one leader. -/
theorem IsLeader.unique [LinearOrder V] {K : MaxClique G} {v w : V} (h : T.IsLeader K v)
    (h' : T.IsLeader K w) : v = w := by
  by_cases hK : K = T.root
  · exact (h.1 hK).unique (h'.1 hK)
  · exact (h.2 hK).unique (h'.2 hK)

/-- The leader of a maximal clique belongs to it. -/
theorem IsLeader.mem [LinearOrder V] {K : MaxClique G} {v : V} (h : T.IsLeader K v) :
    v ∈ K.1 := by
  by_cases hK : K = T.root
  · exact (h.1 hK).1
  · obtain ⟨a, ha, rfl⟩ := (h.2 hK).1
    exact ha.1.1.2.2

variable (T)

/-- **Section 3, the shallowest maximal clique** (`text:3-shallowest`). `C(w)` is well-defined: if
two maximal cliques contain `w`, their least common ancestor must also contain `w`. -/
theorem existsUnique_isShallowest [Finite V] (w : V) : ∃! K, T.IsShallowest w K := by
  obtain ⟨K, hK, hmin⟩ := Set.exists_min_image {K : MaxClique G | w ∈ K.1} T.depth (Set.toFinite _)
    (exists_maxClique_mem G w)
  refine ⟨K, ⟨hK, hmin⟩, fun K' hK' => ?_⟩
  obtain ⟨C, h₁, h₂, hC⟩ := T.exists_common_ancestor_mem hK hK'.1
  rw [← h₁.eq_of_depth_le (hmin C hC), h₂.eq_of_depth_le (hK'.2 C hC)]

/-- `C(w)` is an ancestor of every maximal clique that contains `w`. -/
theorem IsShallowest.isAncestor {T : RootedCliqueTree G} {w : V} {C K : MaxClique G}
    (h : T.IsShallowest w C) (hK : w ∈ K.1) : T.IsAncestor C K := by
  obtain ⟨C', h₁, h₂, hC⟩ := T.exists_common_ancestor_mem h.1 hK
  rwa [← h₁.eq_of_depth_le (h.2 C' hC)]

/-! ### Lemmas 3.10 to 3.15 -/

/-- **Lemma 3.10** (`lem:3.10`). If `H` contains an arc `K₁ → K₂` with label `w`, it also contains
arcs `K₁ → K` and `K → K₂` with label `w` for any node `K` that is a proper descendant of `K₁` and a
proper ancestor of `K₂`. -/
theorem lemma3_10 {w : V} {K₁ K₂ K : MaxClique G} (h : T.Arc w K₁ K₂)
    (h₁ : T.IsProperAncestor K₁ K) (h₂ : T.IsProperAncestor K K₂) :
    T.Arc w K₁ K ∧ T.Arc w K K₂ := by
  have hw : w ∈ K.1 := h₁.1.mem_of_mem h₂.1 h.2.1 h.2.2
  exact ⟨⟨h₁, h.2.1, hw⟩, ⟨h₂, hw, h.2.2⟩⟩

/-- The replacement in the proof of Lemma 3.11: a path of `n` arcs of `H` from an ancestor `K` of
`K₁` to a descendant `K₂` of `K₁` gives a path from `K` to `K₁` with at most `n` arcs. The proof
walks along the path up to its last node `K₀` that is an ancestor of `K₁`. The next node is a proper
descendant of `K₁`, so that Lemma 3.10 gives an arc from `K₀` to `K₁`, unless `K₀ = K₁`. -/
private theorem exists_hasWalk_le {K₁ K₂ : MaxClique G} (h : T.IsAncestor K₁ K₂) {n : ℕ}
    {K : MaxClique G} (hK : T.IsAncestor K K₁) (hn : HasWalk T.arcGraph n K K₂) :
    ∃ m ≤ n, HasWalk T.arcGraph m K K₁ := by
  induction n generalizing K with
  | zero =>
    obtain rfl : K = K₂ := hn
    exact ⟨0, le_rfl, hK.antisymm h⟩
  | succ n ih =>
    obtain ⟨N, ⟨v, hv⟩, hN⟩ := hn
    by_cases hNK : T.IsAncestor N K₁
    · obtain ⟨m, hm, hm'⟩ := ih hNK hN
      exact ⟨m + 1, by omega, N, ⟨v, hv⟩, hm'⟩
    · by_cases hKK : K = K₁
      · exact ⟨0, by omega, hKK⟩
      · -- The nodes of the path are ancestors of `K₂`, as the arcs of `H` go down the tree.
        have hN₂ : T.IsAncestor N K₂ := by
          clear ih hNK hv
          induction n generalizing N with
          | zero => rw [show N = K₂ from hN]; exact T.isAncestor_refl _
          | succ n ih =>
            obtain ⟨M, ⟨w, hw⟩, hM⟩ := hN
            exact hw.1.1.trans (ih M hM)
        have hKN : T.IsAncestor K₁ N :=
          h.chain hN₂ (le_of_not_ge fun hd => hNK (hN₂.chain h hd))
        have hne : K₁ ≠ N := by rintro rfl; exact hNK (T.isAncestor_refl _)
        exact ⟨1, by omega, K₁, ⟨v, (T.lemma3_10 hv ⟨hK, hKK⟩ ⟨hKN, hne⟩).1⟩, rfl⟩

/-- **Lemma 3.11** (`lem:3.11`). If maximal clique `K₁` is an ancestor of maximal clique `K₂`, then
`p(K₁) ≤ p(K₂)`.

The proof takes the last node `K₀` that is an ancestor of `K₁` on a shortest path from `R` to `K₂`.
Departure from the paper: for `K₀ = K₁` the paper concludes `p(K₁) < p(K₂)`, which holds only when
`K₁ ≠ K₂`; the proof concludes `p(K₁) ≤ p(K₂)`. -/
theorem lemma3_11 [Finite V] (hc : G.Connected) {K₁ K₂ : MaxClique G}
    (h : T.IsAncestor K₁ K₂) : T.pathLength K₁ ≤ T.pathLength K₂ := by
  obtain ⟨m, hm, hm'⟩ :=
    T.exists_hasWalk_le h (T.root_isAncestor K₁) (T.hasWalk_pathLength hc K₂)
  exact (ddist_le hm').trans hm

/-- **Lemma 3.12** (`lem:3.12`). If `K₁ = s(K₂)`, then for every maximal clique `K`, that is a
proper descendant of `K₁` and an ancestor of `K₂`, `K₁ = s(K)`. -/
theorem lemma3_12 [Finite V] (hc : G.Connected) {K₁ K₂ K : MaxClique G}
    (h : T.IsSupplier K₂ K₁) (h₁ : T.IsProperAncestor K₁ K) (h₂ : T.IsAncestor K K₂) :
    T.IsSupplier K K₁ := by
  have hK₂ : K₂ ≠ T.root := by
    rintro rfl
    exact h₁.ne_root h₂.eq_root
  obtain ⟨-, hlt, hmax⟩ := h.2 hK₂
  -- `K` is not chosen as the supplier of `K₂`, so `p(K) = p(K₂)`.
  have hp : T.pathLength K = T.pathLength K₂ := by
    refine le_antisymm (T.lemma3_11 hc h₂) (le_of_not_gt fun hK => ?_)
    exact absurd (hmax K h₂ hK) (not_le.2 h₁.depth_lt)
  refine ⟨fun hK => absurd hK h₁.ne_root, fun _ => ⟨h₁.1, hp ▸ hlt, fun K' hK' hK'K => ?_⟩⟩
  exact hmax K' (hK'.trans h₂) (hp ▸ hK'K)

/-- **Corollary 3.13** (`cor:3.13`). Let `K₁, …, K_r` be any path in the tree `T`, such that `K₁` is
a supplier for some `K_i`, `i > 1`. Then `K₁` is a supplier for `K₂`, and the maximal cliques in
`{K₂, K₃, …, K_r}` whose supplier is `K₁` must be consecutive. The node `K_{i+1}` is
`q.getVert i`. -/
theorem corollary3_13 [Finite V] (hc : G.Connected) {K₁ K : MaxClique G} (q : T.tree.Walk K₁ K)
    (hq : q.IsPath) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ q.length)
    (h : T.IsSupplier (q.getVert i) K₁) :
    T.IsSupplier (q.getVert 1) K₁ ∧
      {j | 1 ≤ j ∧ j ≤ q.length ∧ T.IsSupplier (q.getVert j) K₁}.OrdConnected := by
  -- If `K₁` is the supplier of the node at position `k`, it is that of each node before it.
  have key : ∀ {j k : ℕ}, 1 ≤ j → j ≤ k → k ≤ q.length → T.IsSupplier (q.getVert k) K₁ →
      T.IsSupplier (q.getVert j) K₁ := by
    intro j k hj hjk hk hs
    have hT := T.isCliqueTree.isTree
    obtain ⟨h₁, h₂⟩ := RootedTree.ancestor_of_between hT (T.isAncestor_iff.1 hs.isAncestor)
      (RootedTree.getVert_between hT hq hjk hk)
    refine T.lemma3_12 hc hs ⟨T.isAncestor_iff.2 h₁, fun he => ?_⟩ (T.isAncestor_iff.2 h₂)
    have := RootedTree.dist_getVert hT hq (hjk.trans hk)
    rw [← he, SimpleGraph.dist_self] at this
    omega
  exact ⟨key le_rfl hi hir h, ⟨fun j hj k hk m hm =>
    ⟨hj.1.trans hm.1, hm.2.trans hk.2.1, key (hj.1.trans hm.1) hm.2 hk.2.1 hk.2.2⟩⟩⟩

/-- **Lemma 3.14** (`lem:3.14`). For any maximal clique `K`, its leader `v_K` belongs to its
supplier `s(K)`. If `s(K) ≠ R`, then `v_{s(K)} ≠ v_K`.

Departure from the paper: the case `K = R`, where `s(R) = R` contains `v_R`, is treated apart, since
the paper's proof starts from the final arc of a path to `K`. -/
theorem lemma3_14 [Finite V] [LinearOrder V] (hc : G.Connected) {K S : MaxClique G} {v : V}
    (hv : T.IsLeader K v) (hS : T.IsSupplier K S) :
    v ∈ S.1 ∧ (S ≠ T.root → ¬ T.IsLeader S v) := by
  by_cases hK : K = T.root
  · have hS' := hS.1 hK
    exact ⟨by rw [hS', ← hK]; exact hv.mem, fun h => absurd hS' h⟩
  obtain ⟨hSK, hlt, hmax⟩ := hS.2 hK
  constructor
  · -- `J` is the tail of the arc `a(K)`, whose label is `v`.
    obtain ⟨⟨J, v⟩, ⟨⟨harc, n, hn, hnK⟩, -⟩, rfl⟩ := (hv.2 hK).1
    have hJ : T.pathLength J < T.pathLength K := by
      have : T.pathLength J ≤ n := ddist_le hn
      omega
    have hJS : T.IsAncestor J S := harc.1.1.chain hSK (hmax J harc.1.1 hJ)
    exact hJS.mem_of_mem hSK harc.2.1 harc.2.2
  · intro hSR hSv
    -- The final arc of the path `P'` from `R` to `S` is replaced by an arc with head `K`.
    obtain ⟨⟨J, w⟩, ⟨⟨harc, n, hn, hnS⟩, -⟩, rfl⟩ := (hSv.2 hSR).1
    have harc' : T.Arc w J K := by
      refine ⟨⟨harc.1.1.trans hSK, ?_⟩, harc.2.1, hv.mem⟩
      rintro rfl
      exact harc.1.2 (harc.1.1.antisymm hSK)
    have h₁ : T.pathLength J ≤ n := ddist_le hn
    have h₂ := T.pathLength_le_succ hc harc'
    omega

/-- If a maximal clique `K` shares a vertex with the root, then its supplier is the root: the arc
`R → K` gives `p(K) ≤ 1`, so that `p(s(K)) = 0`. -/
theorem IsSupplier.eq_root_of_mem {T : RootedCliqueTree G} [Finite V] (hc : G.Connected)
    {K S : MaxClique G} {v : V} (h : T.IsSupplier K S) (hR : v ∈ T.root.1) (hK : v ∈ K.1) :
    S = T.root := by
  by_cases hKR : K = T.root
  · exact h.1 hKR
  · by_contra hS
    have h₁ := T.pathLength_le_succ hc ⟨⟨T.root_isAncestor K, Ne.symm hKR⟩, hR, hK⟩
    have h₂ := (h.2 hKR).2.1
    have h₃ := T.pathLength_pos hc hS
    rw [pathLength_root] at h₁
    omega

/-- **Lemma 3.15** (`lem:3.15`). If maximal clique `K₁` is an ancestor of maximal clique `K₂`, and
`s(K₁) ≠ s(K₂)`, then `v_{K₂} ∉ s(K₁)`.

Departure from the paper: the inequality `p(s(K₁)) < p(K₁)`, which the paper takes from the
definition of suppliers, does not hold for `K₁ = R`, where `s(R) = R`. In that case the arc `R → K₂`
gives `p(K₂) ≤ 1`, so that the supplier of `K₂` is `R`. -/
theorem lemma3_15 [Finite V] [LinearOrder V] (hc : G.Connected) {K₁ K₂ S₁ S₂ : MaxClique G}
    {v : V} (h : T.IsAncestor K₁ K₂) (hS₁ : T.IsSupplier K₁ S₁) (hS₂ : T.IsSupplier K₂ S₂)
    (hne : S₁ ≠ S₂) (hv : T.IsLeader K₂ v) : v ∉ S₁.1 := by
  intro hvS
  have hK₂ : K₂ ≠ T.root := by
    rintro rfl
    exact hne (hS₁.unique (h.eq_root ▸ hS₂))
  obtain ⟨hS₂K, hlt₂, hmax₂⟩ := hS₂.2 hK₂
  by_cases hK₁ : K₁ = T.root
  · obtain rfl := hS₁.1 hK₁
    exact hne (hS₂.eq_root_of_mem hc hvS hv.mem).symm
  have hS₁K : T.IsAncestor S₁ K₂ := hS₁.isAncestor.trans h
  by_cases hSK : S₁ = K₂
  · -- `s(K₁)`, an ancestor of `K₁`, is `K₂` only for `K₁ = K₂`.
    obtain rfl : K₁ = K₂ := h.antisymm (hSK ▸ hS₁.isAncestor)
    exact hne (hS₁.unique hS₂)
  -- `H` contains an arc from `s(K₁)` to `K₂` with label `v`.
  have h₁ : T.pathLength K₂ ≤ T.pathLength S₁ + 1 :=
    T.pathLength_le_succ hc ⟨⟨hS₁K, hSK⟩, hvS, hv.mem⟩
  obtain ⟨-, hlt₁, hmax₁⟩ := hS₁.2 hK₁
  have h₂ : T.pathLength K₁ ≤ T.pathLength K₂ := T.lemma3_11 hc h
  have h₃ : T.pathLength K₁ = T.pathLength K₂ := by omega
  -- The supplier of `K₂` is an ancestor of `K₁`, by Lemma 3.11, so it is that of `K₁`.
  have h₄ : T.IsAncestor S₂ K₁ := hS₂K.chain h (le_of_not_ge fun hd =>
    absurd (T.lemma3_11 hc (h.chain hS₂K hd)) (by omega))
  exact hne ((hS₁.isAncestor.chain h₄ (hmax₂ S₁ hS₁K (by omega))).eq_of_depth_le
    (hmax₁ S₂ h₄ (by omega)))

end RootedCliqueTree

end Peleg1989
