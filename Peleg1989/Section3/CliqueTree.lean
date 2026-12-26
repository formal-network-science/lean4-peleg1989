module

public import Peleg1989.External.Gavril1974.CliqueTree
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

/-- **Lemma 3.9** (`lem:3.9`). Any two maximal cliques that are adjacent in the tree share a vertex.
The graph `G` is connected, as the paper assumes from there on. -/
theorem lemma3_9 [Finite V] (hc : G.Connected) {T : SimpleGraph (MaxClique G)}
    (hT : IsCliqueTree G T) {K₁ K₂ : MaxClique G} (h : T.Adj K₁ K₂) : (K₁.1 ∩ K₂.1).Nonempty := by
  sorry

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

/-- `v` is the leader `v_K` of the maximal clique `K`: the lowest numbered vertex in `R` for `K = R`,
and otherwise the lowest vertex label of an arc of `A_t(K)`. The order of `V` is the numbering of the
vertices. -/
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

/-! ### The definitions make sense -/

/-- In a connected graph there is a path from `R` to every maximal clique in `H`. -/
theorem reaches_root [Finite V] (hc : G.Connected) (K : MaxClique G) :
    Reaches T.arcGraph T.root K := by
  sorry

/-- Every maximal clique of a connected graph has exactly one leader. -/
theorem existsUnique_isLeader [Finite V] [LinearOrder V] (hc : G.Connected) (K : MaxClique G) :
    ∃! v, T.IsLeader K v := by
  sorry

/-- Every maximal clique of a connected graph has exactly one supplier. -/
theorem existsUnique_isSupplier [Finite V] (hc : G.Connected) (K : MaxClique G) :
    ∃! S, T.IsSupplier K S := by
  sorry

/-- **Section 3, the shallowest maximal clique** (`text:3-shallowest`). `C(w)` is well-defined: if
two maximal cliques contain `w`, their least common ancestor must also contain `w`. -/
theorem existsUnique_isShallowest [Finite V] (w : V) : ∃! K, T.IsShallowest w K := by
  sorry

/-! ### Lemmas 3.10 to 3.15 -/

/-- **Lemma 3.10** (`lem:3.10`). If `H` contains an arc `K₁ → K₂` with label `w`, it also contains
arcs `K₁ → K` and `K → K₂` with label `w` for any node `K` that is a proper descendant of `K₁` and a
proper ancestor of `K₂`. -/
theorem lemma3_10 {w : V} {K₁ K₂ K : MaxClique G} (h : T.Arc w K₁ K₂)
    (h₁ : T.IsProperAncestor K₁ K) (h₂ : T.IsProperAncestor K K₂) :
    T.Arc w K₁ K ∧ T.Arc w K K₂ := by
  sorry

/-- **Lemma 3.11** (`lem:3.11`). If maximal clique `K₁` is an ancestor of maximal clique `K₂`, then
`p(K₁) ≤ p(K₂)`. -/
theorem lemma3_11 [Finite V] (hc : G.Connected) {K₁ K₂ : MaxClique G}
    (h : T.IsAncestor K₁ K₂) : T.pathLength K₁ ≤ T.pathLength K₂ := by
  sorry

/-- **Lemma 3.12** (`lem:3.12`). If `K₁ = s(K₂)`, then for every maximal clique `K`, that is a proper
descendant of `K₁` and an ancestor of `K₂`, `K₁ = s(K)`. -/
theorem lemma3_12 [Finite V] (hc : G.Connected) {K₁ K₂ K : MaxClique G}
    (h : T.IsSupplier K₂ K₁) (h₁ : T.IsProperAncestor K₁ K) (h₂ : T.IsAncestor K K₂) :
    T.IsSupplier K K₁ := by
  sorry

/-- **Corollary 3.13** (`cor:3.13`). Let `K₁, …, K_r` be any path in the tree `T`, such that `K₁` is
a supplier for some `K_i`, `i > 1`. Then `K₁` is a supplier for `K₂`, and the maximal cliques in
`{K₂, K₃, …, K_r}` whose supplier is `K₁` must be consecutive. The node `K_{i+1}` is
`q.getVert i`. -/
theorem corollary3_13 [Finite V] (hc : G.Connected) {K₁ K : MaxClique G} (q : T.tree.Walk K₁ K)
    (hq : q.IsPath) {i : ℕ} (hi : 1 ≤ i) (hir : i ≤ q.length)
    (h : T.IsSupplier (q.getVert i) K₁) :
    T.IsSupplier (q.getVert 1) K₁ ∧
      {j | 1 ≤ j ∧ j ≤ q.length ∧ T.IsSupplier (q.getVert j) K₁}.OrdConnected := by
  sorry

/-- **Lemma 3.14** (`lem:3.14`). For any maximal clique `K`, its leader `v_K` belongs to its supplier
`s(K)`. If `s(K) ≠ R`, then `v_{s(K)} ≠ v_K`. -/
theorem lemma3_14 [Finite V] [LinearOrder V] (hc : G.Connected) {K S : MaxClique G} {v : V}
    (hv : T.IsLeader K v) (hS : T.IsSupplier K S) :
    v ∈ S.1 ∧ (S ≠ T.root → ¬ T.IsLeader S v) := by
  sorry

/-- **Lemma 3.15** (`lem:3.15`). If maximal clique `K₁` is an ancestor of maximal clique `K₂`, and
`s(K₁) ≠ s(K₂)`, then `v_{K₂} ∉ s(K₁)`. -/
theorem lemma3_15 [Finite V] [LinearOrder V] (hc : G.Connected) {K₁ K₂ S₁ S₂ : MaxClique G}
    {v : V} (h : T.IsAncestor K₁ K₂) (hS₁ : T.IsSupplier K₁ S₁) (hS₂ : T.IsSupplier K₂ S₂)
    (hne : S₁ ≠ S₂) (hv : T.IsLeader K₂ v) : v ∉ S₁.1 := by
  sorry

end RootedCliqueTree

end Peleg1989
