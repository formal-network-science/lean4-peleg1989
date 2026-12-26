module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Peleg1989.External.Gilbert1984.Separator
public import Peleg1989.Section3.StarSpanner

/-! # Section 3: the 3-spanner of a chordal graph

Theorem 3.4, the recursive partition of a chordal graph into separating cliques, Lemmas 3.5 and 3.6
and Theorem 3.7. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- **Theorem 3.4** (`thm:3.4`). Every `n`-vertex chordal graph `G` contains a maximal clique `C`
such that if the vertices in `C` are deleted from `G`, every connected component in the graph
induced by any remaining vertices is of size at most `n / 2`. -/
theorem theorem3_4 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ C : MaxClique G, ∀ c : (G.induce (C.1)ᶜ).ConnectedComponent,
      2 * c.supp.ncard ≤ Nat.card V :=
  External.Gilbert1984.exists_separating_clique hG

/-- `C` is a separating clique, as prescribed in Theorem 3.4, of the subgraph of `G` induced by `W`:
a maximal clique of it such that every connected component of the graph induced by `W \ C` has at
most `|W| / 2` vertices. -/
def IsSeparatingClique (G : SimpleGraph V) (W C : Set V) : Prop :=
  C ⊆ W ∧ Maximal (G.induce W).IsClique {x : W | x.1 ∈ C} ∧
    ∀ c : (G.induce (W \ C)).ConnectedComponent, 2 * c.supp.ncard ≤ W.ncard

/-- The choices of the construction: a separating clique `sep W` for each nonempty set `W` of
vertices, a vertex `center W` of it for the star spanner, and for each vertex `v` with a neighbor in
`sep W` one such neighbor `gate v W`, the `w_{ht}` of the paper. The algorithm uses the choices for
the sets `W` that it meets. -/
structure Separation (G : SimpleGraph V) where
  /-- The separating clique `C_{ij}` of the graph `G_{ij}` induced by `W`. -/
  sep : Set V → Set V
  /-- The center of the star on the separating clique of `W`. -/
  center : Set V → V
  /-- A neighbor of `v` in the separating clique of `W`. -/
  gate : V → Set V → V
  isSeparatingClique : ∀ W, W.Nonempty → IsSeparatingClique G W (sep W)
  center_mem : ∀ W, W.Nonempty → center W ∈ sep W
  gate_mem : ∀ v W, (∃ w ∈ sep W, G.Adj v w) → gate v W ∈ sep W ∧ G.Adj v (gate v W)

namespace Separation

variable {G : SimpleGraph V} (S : Separation G)

/-- The collections of the algorithm, as sets of vertices: `level i` is `𝒢_{i+1}`, for
`i = 0, 1, …`. The first is `𝒢_1 = {G}`, and `𝒢_{i+1}` contains the connected components of
`G_{ij} \ C_{ij}` for each `G_{ij} ∈ 𝒢_i`. -/
def level : ℕ → Set (Set V)
  | 0 => {Set.univ}
  | i + 1 => {W' | ∃ W ∈ level i, W.Nonempty ∧
      ∃ c : (G.induce (W \ S.sep W)).ConnectedComponent, W' = Subtype.val '' c.supp}

/-- The set `P` of the ordered pairs `(v, C_{ht})` such that `v` is a vertex in some clique `C_{is}`
with `i > h` and `v` has a neighbor in the clique `C_{ht}`; the clique `C_{ht}` is given by its
level `h` and the set of vertices of `G_{ht}`. -/
def pairs : Set (V × ℕ × Set V) :=
  {x | x.2.2 ∈ S.level x.2.1 ∧ x.2.2.Nonempty ∧ (∃ i > x.2.1, ∃ W ∈ S.level i, x.1 ∈ S.sep W) ∧
    ∃ w ∈ S.sep x.2.2, G.Adj x.1 w}

/-- The edges `E_1`: a star on each separating clique. -/
def edges₁ : Set (Sym2 V) :=
  {e | ∃ i, ∃ W ∈ S.level i, W.Nonempty ∧ ∃ u ∈ S.sep W, u ≠ S.center W ∧ e = s(S.center W, u)}

/-- The edges `E_2`: one edge `(v, w_{ht})` for each element `(v, C_{ht})` of `P`. -/
def edges₂ : Set (Sym2 V) := {e | ∃ x ∈ S.pairs, e = s(x.1, S.gate x.1 x.2.2)}

/-- The spanner `G' = (V, E_1 ∪ E_2)`. -/
def spanner : SimpleGraph V := SimpleGraph.fromEdgeSet (S.edges₁ ∪ S.edges₂)

/-! ### The levels of the partition -/

/-- The first collection is `𝒢_1 = {G}`. -/
theorem mem_level_zero {W : Set V} : W ∈ S.level 0 ↔ W = Set.univ := Iff.rfl

/-- The graphs of `𝒢_{i+1}` are the connected components of the graphs `G_{ij} \ C_{ij}`. -/
theorem mem_level_succ {i : ℕ} {W' : Set V} : W' ∈ S.level (i + 1) ↔ ∃ W ∈ S.level i, W.Nonempty ∧
    ∃ c : (G.induce (W \ S.sep W)).ConnectedComponent, W' = Subtype.val '' c.supp := Iff.rfl

/-- The separating clique of `W` is contained in `W`. -/
theorem sep_subset {W : Set V} (hW : W.Nonempty) : S.sep W ⊆ W := (S.isSeparatingClique W hW).1

/-- The separating clique of `W` is a clique of `G`. -/
theorem isClique_sep {W : Set V} (hW : W.Nonempty) : G.IsClique (S.sep W) := by
  intro u hu v hv huv
  have hC : (G.induce W).IsClique {x : W | x.1 ∈ S.sep W} := (S.isSeparatingClique W hW).2.1.prop
  exact hC (x := ⟨u, S.sep_subset hW hu⟩) hu (y := ⟨v, S.sep_subset hW hv⟩) hv
    fun h => huv (congrArg Subtype.val h)

/-- The graphs of the collections `𝒢_i` have at least one vertex, when `G` has one. -/
theorem nonempty_of_mem_level [Nonempty V] {i : ℕ} {W : Set V} (hW : W ∈ S.level i) :
    W.Nonempty := by
  cases i with
  | zero =>
    rw [S.mem_level_zero.1 hW]
    exact Set.univ_nonempty
  | succ i =>
    obtain ⟨W₀, -, -, c, rfl⟩ := S.mem_level_succ.1 hW
    exact c.nonempty_supp.image _

/-- For `h < i`, every graph of `𝒢_i` is contained in a graph of `𝒢_h`, outside its separating
clique. -/
theorem exists_mem_level_subset_sdiff {h i : ℕ} (hi : h < i) {W : Set V} (hW : W ∈ S.level i) :
    ∃ W₀ ∈ S.level h, W₀.Nonempty ∧ W ⊆ W₀ \ S.sep W₀ := by
  induction i generalizing W with
  | zero => omega
  | succ i ih =>
    obtain ⟨W₁, hW₁, hne, c, rfl⟩ := S.mem_level_succ.1 hW
    have hsub : Subtype.val '' c.supp ⊆ W₁ \ S.sep W₁ := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · obtain ⟨W₀, hW₀, hne₀, h₀⟩ := ih hlt hW₁
      exact ⟨W₀, hW₀, hne₀, (hsub.trans Set.sdiff_subset).trans h₀⟩
    · exact ⟨W₁, hW₁, hne, hsub⟩

/-- Any two graphs in the same collection `𝒢_i` have no common vertex and no edges between them. -/
theorem eq_of_mem_level_of_adj {i : ℕ} {W W' : Set V} (hW : W ∈ S.level i) (hW' : W' ∈ S.level i)
    {u v : V} (hu : u ∈ W) (hv : v ∈ W') (huv : u = v ∨ G.Adj u v) : W = W' := by
  induction i generalizing W W' with
  | zero => rw [S.mem_level_zero.1 hW, S.mem_level_zero.1 hW']
  | succ i ih =>
    obtain ⟨W₁, hW₁, -, c, rfl⟩ := S.mem_level_succ.1 hW
    obtain ⟨W₂, hW₂, -, d, rfl⟩ := S.mem_level_succ.1 hW'
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    obtain rfl : W₁ = W₂ := ih hW₁ hW₂ x.2.1 y.2.1
    have hxy : (G.induce (W₁ \ S.sep W₁)).Reachable x y := by
      rcases huv with h | h
      · rw [Subtype.ext h]
      · exact SimpleGraph.Adj.reachable h
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx hy
    rw [← hx, ← hy, SimpleGraph.ConnectedComponent.sound hxy]

/-- Any graph `G_{ij} ∈ 𝒢_i` has at most `n / 2^{i-1}` vertices. -/
theorem ncard_mul_le [Finite V] {i : ℕ} {W : Set V} (hW : W ∈ S.level i) :
    W.ncard * 2 ^ i ≤ Nat.card V := by
  induction i generalizing W with
  | zero =>
    rw [S.mem_level_zero.1 hW, Set.ncard_univ]
    omega
  | succ i ih =>
    obtain ⟨W₀, hW₀, hne, c, rfl⟩ := S.mem_level_succ.1 hW
    -- Every connected component has at most half of the vertices, by Theorem 3.4.
    have hc := (S.isSeparatingClique W₀ hne).2.2 c
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    calc c.supp.ncard * 2 ^ (i + 1) = 2 * c.supp.ncard * 2 ^ i := by ring
      _ ≤ W₀.ncard * 2 ^ i := Nat.mul_le_mul_right _ hc
      _ ≤ Nat.card V := ih hW₀

/-- Each vertex occurs in exactly one of the separating cliques. -/
theorem existsUnique_mem_sep [Finite V] (v : V) :
    ∃! x : ℕ × Set V, x.2 ∈ S.level x.1 ∧ v ∈ S.sep x.2 := by
  have : Nonempty V := ⟨v⟩
  have hex : ∃ x : ℕ × Set V, x.2 ∈ S.level x.1 ∧ v ∈ S.sep x.2 := by
    by_contra! hno
    -- Otherwise `v` is a vertex of a graph of every collection `𝒢_i`, and the loop does not end.
    have hall : ∀ i, ∃ W ∈ S.level i, v ∈ W := by
      intro i
      induction i with
      | zero => exact ⟨Set.univ, rfl, Set.mem_univ v⟩
      | succ i ih =>
        obtain ⟨W, hW, hv⟩ := ih
        have hv' : v ∈ W \ S.sep W := ⟨hv, hno (i, W) hW⟩
        exact ⟨_, S.mem_level_succ.2 ⟨W, hW, ⟨v, hv⟩,
          (G.induce (W \ S.sep W)).connectedComponentMk ⟨v, hv'⟩, rfl⟩, ⟨v, hv'⟩, rfl, rfl⟩
    obtain ⟨W, hW, hv⟩ := hall (Nat.card V)
    have h₁ := S.ncard_mul_le hW
    have h₂ : 0 < W.ncard := (Set.ncard_pos).2 ⟨v, hv⟩
    have h₃ := Nat.lt_two_pow_self (n := Nat.card V)
    have h₄ := Nat.mul_le_mul_right (2 ^ Nat.card V) h₂
    omega
  have hlt : ∀ i j W W', W ∈ S.level i → W' ∈ S.level j → v ∈ S.sep W → v ∈ S.sep W' →
      ¬ i < j := by
    intro i j W W' hW hW' hv hv' hij
    have hvW' := S.sep_subset (S.nonempty_of_mem_level hW') hv'
    obtain ⟨W₀, hW₀, -, hsub⟩ := S.exists_mem_level_subset_sdiff hij hW'
    have heq := S.eq_of_mem_level_of_adj hW₀ hW (hsub hvW').1
      (S.sep_subset (S.nonempty_of_mem_level hW) hv) (.inl rfl)
    exact (hsub hvW').2 (heq ▸ hv)
  obtain ⟨⟨i, W⟩, hW, hv⟩ := hex
  refine ⟨(i, W), ⟨hW, hv⟩, ?_⟩
  rintro ⟨j, W'⟩ ⟨hW', hv'⟩
  obtain rfl : i = j := le_antisymm (not_lt.1 (hlt j i W' W hW' hW hv' hv))
    (not_lt.1 (hlt i j W W' hW hW' hv hv'))
  dsimp only at hW hv hW' hv'
  rw [S.eq_of_mem_level_of_adj hW hW' (S.sep_subset (S.nonempty_of_mem_level hW) hv)
    (S.sep_subset (S.nonempty_of_mem_level hW') hv') (.inl rfl)]

/-- For any `h < i` there is exactly one graph in `𝒢_h` that contains the graph `G_{ij}`, and none
of the other graphs in `𝒢_h` are even adjacent to `G_{ij}`. -/
theorem existsUnique_level {h i : ℕ} (hi : h < i) {W : Set V} (hW : W ∈ S.level i) :
    ∃ W₀ ∈ S.level h, W ⊆ W₀ ∧
      ∀ W₁ ∈ S.level h, (∃ u ∈ W, ∃ w ∈ W₁, u = w ∨ G.Adj u w) → W₁ = W₀ := by
  obtain ⟨W₀, hW₀, -, hsub⟩ := S.exists_mem_level_subset_sdiff hi hW
  refine ⟨W₀, hW₀, hsub.trans Set.sdiff_subset, ?_⟩
  rintro W₁ hW₁ ⟨u, hu, w, hw, huw⟩
  exact (S.eq_of_mem_level_of_adj hW₀ hW₁ (hsub hu).1 hw huw).symm

/-- **Section 3, the number of iterations** (`text:3-iterations`). The loop of the partition
algorithm has at most `log₂ n + 1` iterations: `𝒢_{i+1}` is empty for `i > log₂ n`. -/
theorem le_logb_of_nonempty_level [Finite V] {i : ℕ} (h : (S.level i).Nonempty) :
    (i : ℝ) ≤ Real.logb 2 (Nat.card V) := by
  cases isEmpty_or_nonempty V
  · cases i with
    | zero => simp
    | succ i =>
      obtain ⟨_, W, -, ⟨v, -⟩, -⟩ := h
      exact isEmptyElim v
  · obtain ⟨W, hW⟩ := h
    have h₁ : 0 < W.ncard := (Set.ncard_pos).2 (S.nonempty_of_mem_level hW)
    have h₂ : i ≤ Nat.log 2 (Nat.card V) := Nat.le_log_of_pow_le one_lt_two
      ((Nat.le_mul_of_pos_left _ h₁).trans (S.ncard_mul_le hW))
    calc (i : ℝ) ≤ Nat.log 2 (Nat.card V) := by exact_mod_cast h₂
      _ ≤ Real.logb 2 (Nat.card V) := by exact_mod_cast Real.natLog_le_logb (Nat.card V) 2

/-- **Section 3, the two sets of edges** (`text:3-disjoint`). The sets `E_1` and `E_2` are disjoint:
the endpoints of an edge of `E_1` are in one separating clique, and those of an edge of `E_2` are in
separating cliques of different levels. -/
theorem disjoint_edges [Finite V] : Disjoint S.edges₁ S.edges₂ := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, W, hW, hne, u, hu, -, rfl⟩
    ⟨⟨v, h, W₂⟩, ⟨hW₂, -, ⟨j, hj, W₁, hW₁, hv⟩, hw⟩, he⟩
  have hgate := (S.gate_mem v W₂ hw).1
  dsimp only at hW₂ hj hv hgate he
  have key : v ∈ S.sep W ∧ S.gate v W₂ ∈ S.sep W := by
    rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨h₁ ▸ S.center_mem W hne, h₂ ▸ hu⟩
    · exact ⟨h₂ ▸ hu, h₁ ▸ S.center_mem W hne⟩
  have h₁ := (S.existsUnique_mem_sep v).unique (y₁ := (j, W₁)) (y₂ := (i, W)) ⟨hW₁, hv⟩
    ⟨hW, key.1⟩
  have h₂ := (S.existsUnique_mem_sep (S.gate v W₂)).unique (y₁ := (h, W₂)) (y₂ := (i, W))
    ⟨hW₂, hgate⟩ ⟨hW, key.2⟩
  have h₃ := congrArg Prod.fst h₁
  have h₄ := congrArg Prod.fst h₂
  dsimp only at h₃ h₄
  omega

/-! ### The number of edges -/

/-- `|E_1| < n`: the stars are on disjoint cliques, and each has one edge fewer than vertices. -/
theorem ncard_edges₁_lt [Finite V] [Nonempty V] : S.edges₁.ncard < Nat.card V := by
  choose x hx hx' using S.existsUnique_mem_sep
  -- Every edge of `E_1` is the edge from the center of a star to one other vertex `u`, and `u`
  -- determines the star.
  have hsub : S.edges₁ ⊆ (fun u => s(S.center (x u).2, u)) '' {u | u ≠ S.center (x u).2} := by
    rintro e ⟨i, W, hW, -, u, hu, huc, rfl⟩
    have hxu : x u = (i, W) := (hx' u (i, W) ⟨hW, hu⟩).symm
    exact ⟨u, by simpa [hxu] using huc, by simp [hxu]⟩
  refine ((Set.ncard_le_ncard hsub).trans Set.ncard_image_le).trans_lt (Set.ncard_lt_card ?_)
  -- The center of the star on the first clique is not such a vertex `u`.
  intro h
  have hc := S.center_mem Set.univ Set.univ_nonempty
  have hxc : x (S.center Set.univ) = (0, Set.univ) :=
    (hx' _ (0, Set.univ) ⟨S.mem_level_zero.2 rfl, hc⟩).symm
  have : S.center Set.univ ∈ {u | u ≠ S.center (x u).2} := by
    rw [h]
    exact Set.mem_univ _
  exact this (by rw [hxc])

/-- The levels of a member `(v, C_{ht})` of `P`: `v` is a vertex of a clique `C_{is}` with `h < i`,
and `i ≤ log₂ n`. -/
theorem lt_log_of_mem_pairs [Finite V] {x : V × ℕ × Set V} (hx : x ∈ S.pairs) :
    x.2.1 < Nat.log 2 (Nat.card V) := by
  obtain ⟨-, -, ⟨i, hi, W, hW, hv⟩, -⟩ := hx
  have : Nonempty V := ⟨x.1⟩
  refine lt_of_lt_of_le hi (Nat.le_log_of_pow_le one_lt_two ?_)
  have h₁ : 0 < W.ncard := (Set.ncard_pos).2 (S.nonempty_of_mem_level hW)
  exact (Nat.le_mul_of_pos_left _ h₁).trans (S.ncard_mul_le hW)

/-- In a member `(v, C_{ht})` of `P`, the vertex `v` and the level `h` determine the clique: only
one graph of `𝒢_h` is adjacent to the graph `G_{ij}` whose separating clique contains `v`. -/
theorem injOn_pairs [Finite V] : Set.InjOn (fun x : V × ℕ × Set V => (x.1, x.2.1)) S.pairs := by
  rintro ⟨v, h, W⟩ ⟨hW, hne, ⟨i, hi, U, hU, hvU⟩, w, hw, hvw⟩ ⟨v', h', W'⟩
    ⟨hW', hne', ⟨i', hi', U', hU', hvU'⟩, w', hw', hvw'⟩ heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have : Nonempty V := ⟨v⟩
  have hUU' : (i, U) = (i', U') := (S.existsUnique_mem_sep v).unique ⟨hU, hvU⟩ ⟨hU', hvU'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hUU'
  have hvU₁ := S.sep_subset (S.nonempty_of_mem_level hU) hvU
  obtain ⟨W₀, -, -, h₀⟩ := S.existsUnique_level hi hU
  have h₁ : W = W₀ := h₀ W hW ⟨v, hvU₁, w, S.sep_subset hne hw, .inr hvw⟩
  have h₂ : W' = W₀ := h₀ W' hW' ⟨v, hvU₁, w', S.sep_subset hne' hw', .inr hvw'⟩
  simp only [h₁, h₂]

/-- The pairs `(v, h)` of a vertex and a level, for the members of `P`, are among the pairs with
`h < ⌊log₂ n⌋`. -/
theorem mapsTo_pairs [Finite V] : Set.MapsTo (fun x : V × ℕ × Set V => (x.1, x.2.1)) S.pairs
    (Set.univ ×ˢ Set.Iio (Nat.log 2 (Nat.card V))) :=
  fun _ hx => ⟨Set.mem_univ _, S.lt_log_of_mem_pairs hx⟩

/-- The set `P` is finite. -/
theorem finite_pairs [Finite V] : S.pairs.Finite :=
  Set.Finite.of_injOn S.mapsTo_pairs S.injOn_pairs (Set.finite_univ.prod (Set.finite_Iio _))

/-- `|P| ≤ n log₂ n`. -/
theorem ncard_pairs_le [Finite V] :
    (S.pairs.ncard : ℝ) ≤ Nat.card V * Real.logb 2 (Nat.card V) := by
  have h₁ : S.pairs.ncard ≤ Nat.card V * Nat.log 2 (Nat.card V) := by
    refine (Set.ncard_le_ncard_of_injOn _ S.mapsTo_pairs S.injOn_pairs
      (Set.finite_univ.prod (Set.finite_Iio _))).trans_eq ?_
    rw [Set.ncard_prod, Set.ncard_univ, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
  calc (S.pairs.ncard : ℝ) ≤ Nat.card V * Nat.log 2 (Nat.card V) := by exact_mod_cast h₁
    _ ≤ Nat.card V * Real.logb 2 (Nat.card V) := by
        gcongr
        exact_mod_cast Real.natLog_le_logb (Nat.card V) 2

/-- Each member of `E_2` corresponds to a member of `P`. -/
theorem ncard_edges₂_le [Finite V] : S.edges₂.ncard ≤ S.pairs.ncard := by
  have : S.edges₂ = (fun x : V × ℕ × Set V => s(x.1, S.gate x.1 x.2.2)) '' S.pairs := by
    ext e
    exact exists_congr fun x => and_congr_right fun _ => eq_comm
  rw [this]
  exact Set.ncard_image_le S.finite_pairs

/-- **Lemma 3.5** (`lem:3.5`). The graph `G' = (V, E_1 ∪ E_2)` has `O(n log n)` edges: `|E_1| < n`,
`|P| ≤ n log₂ n`, and `|E_2| ≤ |P|`, since each member of `E_2` corresponds to a member of `P`. -/
theorem lemma3_5 [Finite V] [Nonempty V] :
    S.edges₁.ncard < Nat.card V ∧
      (S.pairs.ncard : ℝ) ≤ Nat.card V * Real.logb 2 (Nat.card V) ∧
        S.edges₂.ncard ≤ S.pairs.ncard ∧
          (S.spanner.edgeSet.ncard : ℝ) ≤
            Nat.card V + Nat.card V * Real.logb 2 (Nat.card V) := by
  refine ⟨S.ncard_edges₁_lt, S.ncard_pairs_le, S.ncard_edges₂_le, ?_⟩
  have h₁ : S.spanner.edgeSet.ncard ≤ S.edges₁.ncard + S.edges₂.ncard := by
    refine (Set.ncard_le_ncard ?_).trans (Set.ncard_union_le _ _)
    rw [spanner, SimpleGraph.edgeSet_fromEdgeSet]
    exact Set.sdiff_subset
  calc (S.spanner.edgeSet.ncard : ℝ) ≤ S.edges₁.ncard + S.pairs.ncard := by
        exact_mod_cast h₁.trans (Nat.add_le_add_left S.ncard_edges₂_le _)
    _ ≤ _ := add_le_add (by exact_mod_cast S.ncard_edges₁_lt.le) S.ncard_pairs_le

/-! ### The stretch factor -/

/-- The edges of the star on a separating clique are in the spanner. -/
theorem spanner_adj_center {i : ℕ} {W : Set V} (hW : W ∈ S.level i) (hne : W.Nonempty) {u : V}
    (hu : u ∈ S.sep W) (huc : u ≠ S.center W) : S.spanner.Adj (S.center W) u :=
  (SimpleGraph.fromEdgeSet_adj _).2 ⟨.inl ⟨i, W, hW, hne, u, hu, huc, rfl⟩, huc.symm⟩

/-- The edge `(v, w_{ht})` of `E_2` that corresponds to a member `(v, C_{ht})` of `P`. -/
theorem spanner_adj_gate {x : V × ℕ × Set V} (hx : x ∈ S.pairs) :
    S.spanner.Adj x.1 (S.gate x.1 x.2.2) :=
  (SimpleGraph.fromEdgeSet_adj _).2 ⟨.inr ⟨x, hx, rfl⟩, (S.gate_mem _ _ hx.2.2.2).2.ne⟩

/-- The spanner `G' = (V, E_1 ∪ E_2)` is a subgraph of `G`. -/
theorem spanner_le : S.spanner ≤ G := by
  rw [spanner, SimpleGraph.fromEdgeSet_le]
  refine Set.sdiff_subset.trans ?_
  rintro e (⟨i, W, -, hne, u, hu, huc, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact S.isClique_sep hne (S.center_mem W hne) hu huc.symm
  · exact (S.gate_mem _ _ hx.2.2.2).2

/-- An edge `(u, v)` with `u` in a separating clique `C_{ht}` and `v` in a separating clique
`C_{is}`, `i > h`, is replaced by the edge `(v, w_{ht})` of `E_2` and a path of at most 2 edges of
`E_1` from `w_{ht}` to `u`. -/
theorem exists_walk_length_le_three {h i : ℕ} (hi : h < i) {W W' : Set V} (hW : W ∈ S.level h)
    (hne : W.Nonempty) (hW' : W' ∈ S.level i) {u v : V} (hu : u ∈ S.sep W) (hv : v ∈ S.sep W')
    (huv : G.Adj u v) : ∃ p : S.spanner.Walk v u, p.length ≤ 3 := by
  have hx : (v, h, W) ∈ S.pairs := ⟨hW, hne, ⟨i, hi, W', hW', hv⟩, u, hu, huv.symm⟩
  obtain ⟨p, hp⟩ := exists_walk_length_le_two_of_star (H := S.spanner)
    (fun _ hw hwc => S.spanner_adj_center hW hne hw hwc) (S.gate_mem _ _ ⟨u, hu, huv.symm⟩).1 hu
  exact ⟨.cons (S.spanner_adj_gate hx) p, by rw [SimpleGraph.Walk.length_cons]; omega⟩

/-- **Lemma 3.6** (`lem:3.6`). The graph `G' = (V, E_1 ∪ E_2)` is a 3-spanner for `G`. -/
theorem lemma3_6 [Finite V] : IsSpanner G S.spanner 3 := by
  refine (isSpanner_iff_walk S.spanner_le 3).2 fun u v huv => ?_
  suffices ∃ p : S.spanner.Walk u v, p.length ≤ 3 by
    obtain ⟨p, hp⟩ := this
    exact ⟨p, by exact_mod_cast hp⟩
  have : Nonempty V := ⟨u⟩
  obtain ⟨⟨h, W⟩, ⟨hW, hu⟩, -⟩ := S.existsUnique_mem_sep u
  obtain ⟨⟨i, W'⟩, ⟨hW', hv⟩, -⟩ := S.existsUnique_mem_sep v
  dsimp only at hW hu hW' hv
  have hne := S.nonempty_of_mem_level hW
  have hne' := S.nonempty_of_mem_level hW'
  rcases lt_trichotomy h i with hhi | rfl | hhi
  · obtain ⟨p, hp⟩ := S.exists_walk_length_le_three hhi hW hne hW' hu hv huv
    exact ⟨p.reverse, by simpa using hp⟩
  · -- Two graphs in the same `𝒢_i` have no edges between them, so `u` and `v` are in one clique.
    obtain rfl := S.eq_of_mem_level_of_adj hW hW' (S.sep_subset hne hu) (S.sep_subset hne' hv)
      (.inr huv)
    obtain ⟨p, hp⟩ := exists_walk_length_le_two_of_star (H := S.spanner)
      (fun _ hw hwc => S.spanner_adj_center hW hne hw hwc) hu hv
    exact ⟨p, by omega⟩
  · exact S.exists_walk_length_le_three hhi hW' hne' hW hv hu huv.symm

end Separation

/-- Theorem 3.4 for the subgraph of a chordal graph induced by a set `W` of vertices. -/
theorem exists_isSeparatingClique [Finite V] {G : SimpleGraph V} (hG : IsChordal G) (W : Set V) :
    ∃ C, IsSeparatingClique G W C := by
  obtain ⟨C, hC⟩ := theorem3_4 (hG.induce W)
  have hpre : {x : W | x.1 ∈ Subtype.val '' C.1} = C.1 := by
    ext x
    simp
  refine ⟨Subtype.val '' C.1, Subtype.coe_image_subset W C.1, by rw [hpre]; exact C.2,
    fun c => ?_⟩
  -- A component of the graph induced by `W \ C` is contained in a component of `G_W \ C`.
  let φ : G.induce (W \ Subtype.val '' C.1) →g (G.induce W).induce (C.1)ᶜ :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun hx => x.2.2 ⟨_, hx, rfl⟩⟩
      map_rel' := fun h => h }
  have hφ : Function.Injective φ := fun x y hxy =>
    Subtype.ext (congrArg (fun z => (z.1.1 : V)) hxy)
  have hle : c.supp.ncard ≤ (c.map φ).supp.ncard := by
    refine Set.ncard_le_ncard_of_injOn φ (fun x hx => ?_) hφ.injOn
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hx ⊢
    rw [← hx]
    rfl
  have := hC (c.map φ)
  rw [Nat.card_coe_set_eq] at this
  omega

/-- The algorithm can make its choices on a chordal graph, by Theorem 3.4 applied to its induced
subgraphs. -/
theorem exists_separation [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsChordal G) :
    Nonempty (Separation G) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  choose sep hsep using exists_isSeparatingClique hG
  have hcenter : ∀ W : Set V, ∃ c, W.Nonempty → c ∈ sep W := by
    intro W
    by_cases hW : W.Nonempty
    · have : Nonempty W := hW.to_subtype
      obtain ⟨x, hx⟩ : {x : W | x.1 ∈ sep W}.Nonempty := by
        rw [← Set.ne_empty_iff_nonempty]
        intro h
        have hmax := (hsep W).2.1
        rw [h] at hmax
        obtain ⟨x⟩ := this
        exact hmax.le_of_ge (y := {x}) (SimpleGraph.isClique_singleton x) (Set.empty_subset _) rfl
      exact ⟨x, fun _ => hx⟩
    · exact ⟨v₀, fun h => absurd h hW⟩
  choose center hc using hcenter
  have hgate : ∀ (v : V) (W : Set V), ∃ g, (∃ w ∈ sep W, G.Adj v w) → g ∈ sep W ∧ G.Adj v g := by
    intro v W
    by_cases h : ∃ w ∈ sep W, G.Adj v w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨v₀, fun h' => absurd h' h⟩
  choose gate hg using hgate
  exact ⟨⟨sep, center, gate, fun W _ => hsep W, hc, hg⟩⟩

/-- **Theorem 3.7** (`thm:3.7`). For every `n`-vertex chordal graph `G = (V, E)` there is a
3-spanner `G' = (V, E')` with `O(n log n)` edges. -/
theorem theorem3_7 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 3 ∧ (G'.edgeSet.ncard : ℝ) ≤
      Nat.card V + Nat.card V * Real.logb 2 (Nat.card V) := by
  cases isEmpty_or_nonempty V
  · refine ⟨G, isSpanner_self G (by norm_num), ?_⟩
    rw [Set.eq_empty_of_isEmpty G.edgeSet]
    simp
  · obtain ⟨S⟩ := exists_separation hG
    exact ⟨S.spanner, S.lemma3_6, S.lemma3_5.2.2.2⟩

end Peleg1989
