module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Tactic.IntervalCases
public import Peleg1989.Section2.Reduction

/-! # Section 4: the reduction for directed graphs

The reduction of Theorem 2.2, from Edge Dominating Set for bipartite graphs, extended to directed
graphs. The paper says that the result "is naturally extended to this case", without a proof. The
directed version of `G(H)` has the edges of `H = (X, Y, A)` directed from `X` to `Y`,
and each edge of the triangles `x_i, x_j, x_{ij}` and `y_i, y_j, y_{ij}` in both directions.

A directed 2-spanner contains at least three arcs of every triangle: one that enters `x_{ij}`, one
that leaves it, and a third one. Three arcs suffice, those of a directed cycle, but then only one of
the arcs `x_i → x_j` and `x_j → x_i` is present. The arc `x_i → y_j` of `H` is replaced by
`x_i → x_k → y_j` or by `x_i → y_k → y_j`, so the arcs of `H` in the spanner form an edge dominating
set. Conversely, the triangles can be oriented for every minimal edge dominating set `A'`
(`exists_orientations`), because its connected components are stars: the components are put in a
linear order, the cycles in `X` follow this order and those in `Y` follow the reverse order. So `H`
has an edge dominating set of size at most `K` iff the directed graph has a 2-spanner with at most
`K + 3 (n_x choose 2) + 3 (n_y choose 2)` arcs (`exists_isDirectedSpanner_two_iff`). -/

@[expose] public section

namespace Peleg1989

open External.GareyJohnson1979

/-- `D'` is a 2-spanner of the directed graph `D` iff every arc `u → v` of `D` that is not in `D'`
and is not a loop is replaced by two arcs `u → w → v` of `D'`. -/
theorem isDirectedSpanner_two_iff {V : Type*} {D D' : Digraph V} (hD : D' ≤ D) :
    IsDirectedSpanner D D' 2 ↔
      ∀ u v, D.Adj u v → u = v ∨ D'.Adj u v ∨ ∃ w, D'.Adj u w ∧ D'.Adj w v := by
  rw [isDirectedSpanner_iff_walk hD zero_le_two]
  refine forall₂_congr fun u v => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, hn, h⟩
    have h2 : n ≤ 2 := by exact_mod_cast h
    interval_cases n
    · exact .inl hn
    · exact .inr (.inl (hasWalk_one.1 hn))
    · obtain ⟨w, huw, hwv⟩ := hn
      exact .inr (.inr ⟨w, huw, hasWalk_one.1 hwv⟩)
  · rintro (h | h | ⟨w, huw, hwv⟩)
    · exact ⟨0, h, by norm_num⟩
    · exact ⟨1, hasWalk_one.2 h, by norm_num⟩
    · exact ⟨2, ⟨w, huw, hasWalk_one.2 hwv⟩, by norm_num⟩

section Reduction

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-! ### The directed graph of the reduction -/

/-- The directed version of `G(H)`: the edges `A` of `H`, directed from `X` to `Y`, and both
directions of every edge of the triangles `x_i, x_j, x_{ij}` and `y_i, y_j, y_{ij}`. -/
def directedReductionGraph (A : Set (X × Y)) : Digraph (Vertex X Y) where
  Adj
    | .x i, .y j => (i, j) ∈ A
    | .x i, .x j => i ≠ j
    | .y i, .y j => i ≠ j
    | .x k, .xx i j _ => k = i ∨ k = j
    | .xx i j _, .x k => k = i ∨ k = j
    | .y k, .yy i j _ => k = i ∨ k = j
    | .yy i j _, .y k => k = i ∨ k = j
    | _, _ => False

/-- The arcs of the directed graph are the edges of `H`, directed from `X` to `Y`, and both
directions of the edges `E_{xy}` of `G(H)`. -/
theorem directedReductionGraph_adj_iff {A : Set (X × Y)} {u v : Vertex X Y} :
    (directedReductionGraph A).Adj u v ↔
      (∃ e ∈ A, u = .x e.1 ∧ v = .y e.2) ∨ s(u, v) ∈ triangleSet X Y := by
  constructor
  · intro h
    cases u with
    | x i =>
      cases v with
      | x j =>
        rcases lt_or_gt_of_ne h with hij | hij
        · exact .inr (.inl (.inl ⟨i, j, hij, .inl rfl⟩))
        · exact .inr (.inl (.inl ⟨j, i, hij, .inl Sym2.eq_swap⟩))
      | y j => exact .inl ⟨(i, j), h, rfl, rfl⟩
      | xx a b hab =>
        rcases h with rfl | rfl
        · exact .inr (.inl (.inl ⟨_, _, hab, .inr rfl⟩))
        · exact .inr (.inr (.inl ⟨_, _, hab, rfl⟩))
      | yy => exact h.elim
    | y i =>
      cases v with
      | x => exact h.elim
      | y j =>
        rcases lt_or_gt_of_ne h with hij | hij
        · exact .inr (.inl (.inr ⟨i, j, hij, .inl rfl⟩))
        · exact .inr (.inl (.inr ⟨j, i, hij, .inl Sym2.eq_swap⟩))
      | xx => exact h.elim
      | yy a b hab =>
        rcases h with rfl | rfl
        · exact .inr (.inl (.inr ⟨_, _, hab, .inr rfl⟩))
        · exact .inr (.inr (.inr ⟨_, _, hab, rfl⟩))
    | xx a b hab =>
      cases v with
      | x k =>
        rcases h with rfl | rfl
        · exact .inr (.inl (.inl ⟨_, _, hab, .inr Sym2.eq_swap⟩))
        · exact .inr (.inr (.inl ⟨_, _, hab, Sym2.eq_swap⟩))
      | _ => exact h.elim
    | yy a b hab =>
      cases v with
      | y k =>
        rcases h with rfl | rfl
        · exact .inr (.inl (.inr ⟨_, _, hab, .inr Sym2.eq_swap⟩))
        · exact .inr (.inr (.inr ⟨_, _, hab, Sym2.eq_swap⟩))
      | _ => exact h.elim
  · rintro (⟨e, he, rfl, rfl⟩ | (⟨i, j, hij, h | h⟩ | ⟨i, j, hij, h | h⟩) |
      ⟨i, j, hij, h⟩ | ⟨i, j, hij, h⟩)
    · exact he
    all_goals
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals simp [directedReductionGraph, hij.ne, hij.ne']

/-- The number of the pairs `i < j`. -/
private theorem card_filter_lt_eq_choose (X : Type*) [LinearOrder X] [Fintype X] :
    (Finset.univ.filter fun p : X × X => p.1 < p.2).card = (Fintype.card X).choose 2 := by
  have h : (Finset.univ.filter fun p : X × X => p.1 < p.2).card =
      (Finset.univ.filter fun p : X × X => p.2 < p.1).card :=
    Finset.card_bij (fun p _ => p.swap) (by simp) (fun _ _ _ _ h => Prod.swap_injective h)
      (fun p hp => ⟨p.swap, by simpa using hp, by simp⟩)
  have h2 : (Finset.univ : Finset X).offDiag =
      (Finset.univ.filter fun p : X × X => p.1 < p.2) ∪
        Finset.univ.filter fun p : X × X => p.2 < p.1 := by
    ext p
    simp
  have h3 := congrArg Finset.card h2
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2),
    ← h, Finset.offDiag_card, Finset.card_univ] at h3
  rw [Nat.choose_two_right, Nat.mul_sub_one, h3]
  omega

/-- The triangle that contains an arc between two of its vertices, given by its pair `i < j`: no
triangle for the arcs of `H`. -/
private def triangleOf : Vertex X Y × Vertex X Y → Option ((X × X) ⊕ (Y × Y))
  | (.x i, .x j) => some (.inl (min i j, max i j))
  | (.y i, .y j) => some (.inr (min i j, max i j))
  | (.x _, .xx i j _) => some (.inl (i, j))
  | (.xx i j _, .x _) => some (.inl (i, j))
  | (.y _, .yy i j _) => some (.inr (i, j))
  | (.yy i j _, .y _) => some (.inr (i, j))
  | _ => none

open Classical in
/-- The arcs of a subgraph are counted by the arcs of `H` and by the arcs of each triangle. -/
private theorem ncard_arcs_eq [Fintype X] [Fintype Y] {A : Set (X × Y)} {D : Digraph (Vertex X Y)}
    (hD : D ≤ directedReductionGraph A) [Fintype (arcs D)] :
    (arcs D).ncard = {e : X × Y | D.Adj (.x e.1) (.y e.2)}.ncard +
      (∑ p : X × X with p.1 < p.2,
        ((arcs D).toFinset.filter fun a => triangleOf a = some (.inl p)).card +
      ∑ p : Y × Y with p.1 < p.2,
        ((arcs D).toFinset.filter fun a => triangleOf a = some (.inr p)).card) := by
  have hmaps : ∀ a ∈ (arcs D).toFinset, triangleOf a ∈ Finset.insertNone
      ((Finset.univ.filter fun p : X × X => p.1 < p.2).disjSum
        (Finset.univ.filter fun p : Y × Y => p.1 < p.2)) := by
    rintro ⟨u, v⟩ h
    have h' := hD (Set.mem_toFinset.1 h)
    cases u <;> cases v <;> first
      | exact h'.elim
      | exact Finset.none_mem_insertNone
      | refine Finset.some_mem_insertNone.2 ?_
    all_goals simp_all
    all_goals exact fun h => h' h.symm
  have hcross : ((arcs D).toFinset.filter fun a => triangleOf a = none).card =
      {e : X × Y | D.Adj (.x e.1) (.y e.2)}.ncard := by
    rw [← Set.ncard_image_of_injective {e : X × Y | D.Adj (.x e.1) (.y e.2)}
      (f := fun e => ((.x e.1, .y e.2) : Vertex X Y × Vertex X Y))
      (fun e f h => by simpa [Prod.ext_iff] using h), ← Set.ncard_coe_finset]
    congr 1
    ext ⟨u, v⟩
    rw [Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset]
    simp only [arcs, Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, h2⟩
      have h' := hD h
      cases u <;> cases v <;> first
        | exact ⟨_, _, h, rfl, rfl⟩
        | exact h'.elim
        | exact absurd h2 (Option.some_ne_none _)
    · rintro ⟨i, j, h, rfl, rfl⟩
      exact ⟨h, rfl⟩
  rw [Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_insertNone, Finset.sum_disjSum, hcross]

/-! ### Orientations of the triangles for an edge dominating set -/

/-- An edge dominating set contains one whose components are stars: it has no path of three
edges. -/
private theorem exists_starForest [Finite X] [Finite Y] {A A' : Set (X × Y)}
    (h : IsEdgeDominating A A') :
    ∃ F ⊆ A', IsEdgeDominating A F ∧
      ∀ x x' y y', (x, y') ∈ F → (x', y') ∈ F → (x', y) ∈ F → x = x' ∨ y = y' := by
  obtain ⟨F, hF, hmin⟩ := (Set.toFinite {F | F ⊆ A' ∧ IsEdgeDominating A F}).exists_minimal
    ⟨A', subset_rfl, h⟩
  refine ⟨F, hF.1, hF.2, fun x x' y y' h1 h2 h3 => ?_⟩
  by_contra! hne
  have hdom : IsEdgeDominating A (F \ {(x', y')}) := by
    refine ⟨Set.sdiff_subset.trans hF.2.1, fun e he => ?_⟩
    by_cases heF : e ∈ F
    · obtain rfl : e = (x', y') := by
        by_contra hne'
        exact he.2 ⟨heF, hne'⟩
      exact ⟨(x, y'), ⟨h1, by simp [hne.1]⟩, .inr rfl⟩
    · obtain ⟨f, hf, hfe⟩ := hF.2.2 e ⟨he.1, heF⟩
      by_cases hf' : f = (x', y')
      · subst hf'
        rcases hfe with hfe | hfe
        · exact ⟨(x', y), ⟨h3, by simp [hne.2]⟩, .inl hfe⟩
        · exact ⟨(x, y'), ⟨h1, by simp [hne.1]⟩, .inr hfe⟩
      · exact ⟨f, ⟨hf, hf'⟩, hfe⟩
  exact (hmin ⟨Set.sdiff_subset.trans hF.1, hdom⟩ Set.sdiff_subset h2).2 rfl

/-- For an edge dominating set `F` whose components are stars, the pairs of `X` and the pairs of `Y`
have orientations such that every edge `(x, y)` outside `F` is replaced by `x → x' → y` or by
`x → y' → y`. The components are put in a linear order, with the vertices that `F` does not touch
below all of them: the pairs of `X` are oriented upwards and the pairs of `Y` downwards. -/
theorem exists_orientations [Finite X] [Finite Y] {A F : Set (X × Y)} (hF : IsEdgeDominating A F)
    (hstar : ∀ x x' y y', (x, y') ∈ F → (x', y') ∈ F → (x', y) ∈ F → x = x' ∨ y = y') :
    ∃ (r : X → X → Prop) (s : Y → Y → Prop), (∀ a b, a ≠ b → (r a b ↔ ¬ r b a)) ∧
      (∀ a b, a ≠ b → (s a b ↔ ¬ s b a)) ∧
        ∀ e ∈ A \ F, (∃ x, r e.1 x ∧ (x, e.2) ∈ F) ∨ ∃ y, (e.1, y) ∈ F ∧ s y e.2 := by
  classical
  cases nonempty_fintype X
  -- The number of the component of a vertex is its greatest vertex in `X`.
  let ρ : X → WithBot X := fun x =>
    (Finset.univ.filter fun x' => ∃ y, (x, y) ∈ F ∧ (x', y) ∈ F).max
  let σ : Y → WithBot X := fun y => (Finset.univ.filter fun x' => (x', y) ∈ F).max
  have hρσ : ∀ x y, (x, y) ∈ F → ρ x = σ y := by
    intro x y h
    refine congrArg Finset.max (Finset.filter_congr fun x' _ => ⟨?_, fun h' => ⟨y, h, h'⟩⟩)
    rintro ⟨y', h1, h2⟩
    rcases hstar x' x y y' h2 h1 h with rfl | rfl
    exacts [h, h2]
  have hρ : ∀ x, ρ x ≠ ⊥ → ∃ y, (x, y) ∈ F := by
    intro x h
    obtain ⟨x', hx'⟩ := Finset.ne_empty_iff_nonempty.1 (mt Finset.max_eq_bot.2 h)
    obtain ⟨y, hy, -⟩ := (Finset.mem_filter.1 hx').2
    exact ⟨y, hy⟩
  have hσ : ∀ y, σ y ≠ ⊥ → ∃ x, (x, y) ∈ F := by
    intro y h
    obtain ⟨x', hx'⟩ := Finset.ne_empty_iff_nonempty.1 (mt Finset.max_eq_bot.2 h)
    exact ⟨x', (Finset.mem_filter.1 hx').2⟩
  have hbot : ∀ x y, (x, y) ∈ F → σ y ≠ ⊥ := by
    intro x y h h'
    have := Finset.max_eq_bot.1 h'
    exact Finset.notMem_empty x (this ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hmem : ∀ x y, ρ x = σ y → σ y ≠ ⊥ → (x, y) ∈ F := by
    intro x y h h'
    obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.1 h'
    have h1 := (Finset.mem_filter.1 (Finset.mem_of_max hm.symm)).2
    obtain ⟨y', h2, h3⟩ := (Finset.mem_filter.1 (Finset.mem_of_max (h.trans hm.symm))).2
    rcases hstar x m y y' h2 h3 h1 with rfl | rfl
    exacts [h1, h2]
  refine ⟨fun a b => toLex (ρ a, a) < toLex (ρ b, b), fun a b => toLex (σ b, b) < toLex (σ a, a),
    fun a b hab => ?_, fun a b hab => ?_, ?_⟩
  · have hne : toLex (ρ a, a) ≠ toLex (ρ b, b) := fun h => hab (congrArg (fun p => (ofLex p).2) h)
    exact ⟨fun h => lt_asymm h, fun h => (not_lt.1 h).lt_of_ne hne⟩
  · have hne : toLex (σ b, b) ≠ toLex (σ a, a) :=
      fun h => hab (congrArg (fun p => (ofLex p).2) h).symm
    exact ⟨fun h => lt_asymm h, fun h => (not_lt.1 h).lt_of_ne hne⟩
  · rintro ⟨x, y⟩ he
    rcases lt_trichotomy (ρ x) (σ y) with h | h | h
    · obtain ⟨x', hx'⟩ := hσ y (bot_le.trans_lt h).ne'
      exact .inl ⟨x', Prod.Lex.toLex_lt_toLex.2 (.inl ((hρσ x' y hx').symm ▸ h)), hx'⟩
    · by_cases h0 : σ y = ⊥
      · obtain ⟨⟨x', y'⟩, hf, hfe | hfe⟩ := hF.2 _ he
        · obtain rfl : x' = x := hfe
          exact absurd (h ▸ h0) ((hρσ x' y' hf) ▸ hbot x' y' hf)
        · obtain rfl : y' = y := hfe
          exact absurd h0 (hbot x' y' hf)
      · exact absurd (hmem x y h h0) he.2
    · obtain ⟨y', hy'⟩ := hρ x (bot_le.trans_lt h).ne'
      exact .inr ⟨y', hy', Prod.Lex.toLex_lt_toLex.2 (.inl ((hρσ x y' hy') ▸ h))⟩

/-- The subgraph with the arcs `A'` of `H` and, in every triangle, the three arcs of a directed
cycle: `x_i → x_j → x_{ij} → x_i` if `r x_i x_j`, and the opposite cycle if `r x_j x_i`, and
similarly for `Y` with the relation `s`. -/
def orientedGraph (A' : Set (X × Y)) (r : X → X → Prop) (s : Y → Y → Prop) :
    Digraph (Vertex X Y) where
  Adj
    | .x i, .y j => (i, j) ∈ A'
    | .x i, .x j => i ≠ j ∧ r i j
    | .y i, .y j => i ≠ j ∧ s i j
    | .x k, .xx i j _ => k = j ∧ r i j ∨ k = i ∧ r j i
    | .xx i j _, .x k => k = i ∧ r i j ∨ k = j ∧ r j i
    | .y k, .yy i j _ => k = j ∧ s i j ∨ k = i ∧ s j i
    | .yy i j _, .y k => k = i ∧ s i j ∨ k = j ∧ s j i
    | _, _ => False

/-- The oriented triangles have at most three arcs each. -/
private theorem card_triangle_orientedGraph_le {A' : Set (X × Y)} {r : X → X → Prop}
    {s : Y → Y → Prop} (hr : ∀ a b, a ≠ b → (r a b ↔ ¬ r b a))
    (hs : ∀ a b, a ≠ b → (s a b ↔ ¬ s b a)) [Fintype (arcs (orientedGraph A' r s))]
    [DecidableEq ((X × X) ⊕ (Y × Y))] :
    (∀ p : X × X, p.1 < p.2 → ((arcs (orientedGraph A' r s)).toFinset.filter
      fun a => triangleOf a = some (.inl p)).card ≤ 3) ∧
    ∀ p : Y × Y, p.1 < p.2 → ((arcs (orientedGraph A' r s)).toFinset.filter
      fun a => triangleOf a = some (.inr p)).card ≤ 3 := by
  classical
  constructor
  · rintro ⟨i, j⟩ hij
    have hr' := hr i j hij.ne
    clear hr hs
    by_cases h : r i j
    · refine le_trans (Finset.card_le_card (t := {(.x i, .x j), (.x j, .xx i j hij),
        (.xx i j hij, .x i)}) ?_) Finset.card_le_three
      rintro ⟨u, v⟩ hu
      rw [Finset.mem_filter, Set.mem_toFinset] at hu
      cases u <;> cases v <;> simp_all [triangleOf, orientedGraph, arcs]
      all_goals grind
    · refine le_trans (Finset.card_le_card (t := {(.x j, .x i), (.x i, .xx i j hij),
        (.xx i j hij, .x j)}) ?_) Finset.card_le_three
      rintro ⟨u, v⟩ hu
      rw [Finset.mem_filter, Set.mem_toFinset] at hu
      cases u <;> cases v <;> simp_all [triangleOf, orientedGraph, arcs]
      all_goals grind
  · rintro ⟨i, j⟩ hij
    have hs' := hs i j hij.ne
    clear hr hs
    by_cases h : s i j
    · refine le_trans (Finset.card_le_card (t := {(.y i, .y j), (.y j, .yy i j hij),
        (.yy i j hij, .y i)}) ?_) Finset.card_le_three
      rintro ⟨u, v⟩ hu
      rw [Finset.mem_filter, Set.mem_toFinset] at hu
      cases u <;> cases v <;> simp_all [triangleOf, orientedGraph, arcs]
      all_goals grind
    · refine le_trans (Finset.card_le_card (t := {(.y j, .y i), (.y i, .yy i j hij),
        (.yy i j hij, .y j)}) ?_) Finset.card_le_three
      rintro ⟨u, v⟩ hu
      rw [Finset.mem_filter, Set.mem_toFinset] at hu
      cases u <;> cases v <;> simp_all [triangleOf, orientedGraph, arcs]
      all_goals grind

/-- The oriented graph is a subgraph of the directed graph of the reduction. -/
theorem orientedGraph_le {A A' : Set (X × Y)} (hA : A' ⊆ A) (r : X → X → Prop)
    (s : Y → Y → Prop) : orientedGraph A' r s ≤ directedReductionGraph A := by
  intro u v h
  cases u <;> cases v <;> first
    | exact h.elim
    | exact hA h
    | exact h.1
    | exact h.elim (fun h => .inl h.1) (fun h => .inr h.1)
    | exact h.elim (fun h => .inr h.1) (fun h => .inl h.1)

/-- The oriented graph is a 2-spanner if every edge of `H` outside `A'` is replaced by an arc
between two vertices of the same side and an arc of `A'`. -/
theorem isDirectedSpanner_orientedGraph {A A' : Set (X × Y)} (hA : A' ⊆ A) {r : X → X → Prop}
    {s : Y → Y → Prop} (hr : ∀ a b, a ≠ b → (r a b ↔ ¬ r b a))
    (hs : ∀ a b, a ≠ b → (s a b ↔ ¬ s b a))
    (h : ∀ e ∈ A \ A', (∃ x, r e.1 x ∧ (x, e.2) ∈ A') ∨ ∃ y, (e.1, y) ∈ A' ∧ s y e.2) :
    IsDirectedSpanner (directedReductionGraph A) (orientedGraph A' r s) 2 := by
  have hX : ∀ a b : X, a < b → r a b ∧ ¬ r b a ∨ r b a ∧ ¬ r a b := fun a b hab => by
    have := hr a b hab.ne
    tauto
  have hY : ∀ a b : Y, a < b → s a b ∧ ¬ s b a ∨ s b a ∧ ¬ s a b := fun a b hab => by
    have := hs a b hab.ne
    tauto
  rw [isDirectedSpanner_two_iff (orientedGraph_le hA r s)]
  intro u v huv
  refine .inr ?_
  cases u with
  | x i =>
    cases v with
      | x j =>
        rcases lt_or_gt_of_ne huv with hij | hij <;> rcases hX _ _ hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨huv, h1⟩
        · exact .inr ⟨.xx i j hij, .inr ⟨rfl, h1⟩, .inr ⟨rfl, h1⟩⟩
        · exact .inr ⟨.xx j i hij, .inl ⟨rfl, h1⟩, .inl ⟨rfl, h1⟩⟩
        · exact .inl ⟨huv, h1⟩
      | y j =>
        by_cases hij : (i, j) ∈ A'
        · exact .inl hij
        · obtain ⟨x, h1, h2⟩ | ⟨y, h1, h2⟩ := h (i, j) ⟨huv, hij⟩
          · exact .inr ⟨.x x, ⟨fun e => hij (e ▸ h2), h1⟩, h2⟩
          · exact .inr ⟨.y y, h1, ⟨fun e => hij (e ▸ h1), h2⟩⟩
      | xx a b hab =>
        rcases huv with rfl | rfl <;> rcases hX _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨.x b, ⟨hab.ne, h1⟩, .inl ⟨rfl, h1⟩⟩
        · exact .inl (.inr ⟨rfl, h1⟩)
        · exact .inl (.inl ⟨rfl, h1⟩)
        · exact .inr ⟨.x a, ⟨hab.ne', h1⟩, .inr ⟨rfl, h1⟩⟩
      | yy => exact huv.elim
  | y i =>
    cases v with
      | x => exact huv.elim
      | y j =>
        rcases lt_or_gt_of_ne huv with hij | hij <;> rcases hY _ _ hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨huv, h1⟩
        · exact .inr ⟨.yy i j hij, .inr ⟨rfl, h1⟩, .inr ⟨rfl, h1⟩⟩
        · exact .inr ⟨.yy j i hij, .inl ⟨rfl, h1⟩, .inl ⟨rfl, h1⟩⟩
        · exact .inl ⟨huv, h1⟩
      | xx => exact huv.elim
      | yy a b hab =>
        rcases huv with rfl | rfl <;> rcases hY _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inr ⟨.y b, ⟨hab.ne, h1⟩, .inl ⟨rfl, h1⟩⟩
        · exact .inl (.inr ⟨rfl, h1⟩)
        · exact .inl (.inl ⟨rfl, h1⟩)
        · exact .inr ⟨.y a, ⟨hab.ne', h1⟩, .inr ⟨rfl, h1⟩⟩
  | xx a b hab =>
    cases v with
      | x k =>
        rcases huv with rfl | rfl <;> rcases hX _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (.inl ⟨rfl, h1⟩)
        · exact .inr ⟨.x b, .inr ⟨rfl, h1⟩, ⟨hab.ne', h1⟩⟩
        · exact .inr ⟨.x a, .inl ⟨rfl, h1⟩, ⟨hab.ne, h1⟩⟩
        · exact .inl (.inr ⟨rfl, h1⟩)
      | _ => exact huv.elim
  | yy a b hab =>
    cases v with
      | y k =>
        rcases huv with rfl | rfl <;> rcases hY _ _ hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (.inl ⟨rfl, h1⟩)
        · exact .inr ⟨.y b, .inr ⟨rfl, h1⟩, ⟨hab.ne', h1⟩⟩
        · exact .inr ⟨.y a, .inl ⟨rfl, h1⟩, ⟨hab.ne, h1⟩⟩
        · exact .inl (.inr ⟨rfl, h1⟩)
      | _ => exact huv.elim

/-- Let `S` be a set of arcs of a triangle `a, b, c` in which the arcs `a → c`, `b → c` and `c → a`
are present or replaced by two arcs. Then `S` has at least three elements: an arc between `a` and
`b`, one that enters `c` and one that leaves it, or else the arcs `a → c`, `b → c` and `c → a`. -/
private theorem three_le_card_of_triangle {α : Type*} {S : Finset α} {ab ba ac ca bc cb : α}
    (hne : [ab, ba, ac, ca, bc, cb].Nodup) (h1 : ac ∈ S ∨ ab ∈ S ∧ bc ∈ S)
    (h2 : bc ∈ S ∨ ba ∈ S ∧ ac ∈ S) (h3 : ca ∈ S ∨ cb ∈ S ∧ ba ∈ S) :
    3 ≤ S.card := by
  classical
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
  obtain ⟨⟨-, e1, e2, e3, e4⟩, ⟨f1, f2, f3, f4⟩, ⟨g1, g2, g3⟩, ⟨k1, k2⟩, l1, -⟩ := hne
  refine Finset.two_lt_card.2 ?_
  have hin : ac ∈ S ∨ bc ∈ S := h1.imp_right And.right
  have hout : ca ∈ S ∨ cb ∈ S := h3.imp_right And.left
  by_cases hab : ab ∈ S
  · rcases hin with h | h <;> rcases hout with h' | h' <;>
      exact ⟨ab, hab, _, h, _, h', by assumption, by assumption,
        by first | assumption | exact k1 ∘ .symm⟩
  by_cases hba : ba ∈ S
  · rcases hin with h | h <;> rcases hout with h' | h' <;>
      exact ⟨ba, hba, _, h, _, h', by assumption, by assumption,
        by first | assumption | exact k1 ∘ .symm⟩
  · exact ⟨ac, h1.resolve_right fun h => hab h.1, bc, h2.resolve_right fun h => hba h.1,
      ca, h3.resolve_right fun h => hba h.2, g2, g1, k1 ∘ .symm⟩

/-- A directed 2-spanner has at least three arcs in every triangle. -/
private theorem three_le_card_triangle {A : Set (X × Y)} {D : Digraph (Vertex X Y)}
    (hD : IsDirectedSpanner (directedReductionGraph A) D 2) [Fintype (arcs D)]
    [DecidableEq ((X × X) ⊕ (Y × Y))] :
    (∀ p : X × X, p.1 < p.2 →
      3 ≤ ((arcs D).toFinset.filter fun a => triangleOf a = some (.inl p)).card) ∧
    ∀ p : Y × Y, p.1 < p.2 →
      3 ≤ ((arcs D).toFinset.filter fun a => triangleOf a = some (.inr p)).card := by
  have hspan := (isDirectedSpanner_two_iff hD.1).1 hD
  constructor
  · rintro ⟨a, b⟩ hab
    have hmem (u v : Vertex X Y) (ht : triangleOf (u, v) = some (.inl (a, b))) (h : D.Adj u v) :
        (u, v) ∈ (arcs D).toFinset.filter fun e => triangleOf e = some (.inl (a, b)) :=
      Finset.mem_filter.2 ⟨Set.mem_toFinset.2 h, ht⟩
    have t1 : triangleOf ((.x a, .x b) : Vertex X Y × Vertex X Y) = some (.inl (a, b)) := by
      simp [triangleOf, min_eq_left hab.le, max_eq_right hab.le]
    have t2 : triangleOf ((.x b, .x a) : Vertex X Y × Vertex X Y) = some (.inl (a, b)) := by
      simp [triangleOf, min_eq_right hab.le, max_eq_left hab.le]
    refine three_le_card_of_triangle (ab := (.x a, .x b)) (ba := (.x b, .x a))
      (ac := (.x a, .xx a b hab)) (ca := (.xx a b hab, .x a)) (bc := (.x b, .xx a b hab))
      (cb := (.xx a b hab, .x b)) (by simp [hab.ne, hab.ne']) ?_ ?_ ?_
    · obtain h | h | ⟨w, h1, h2⟩ := hspan (.x a) (.xx a b hab) (.inl rfl)
      · cases h
      · exact .inl (hmem _ _ rfl h)
      · cases w with
        | x w =>
          rcases hD.1 h2 with rfl | rfl
          · exact absurd rfl (hD.1 h1)
          · exact .inr ⟨hmem _ _ t1 h1, hmem _ _ rfl h2⟩
        | _ => exact (hD.1 h2).elim
    · obtain h | h | ⟨w, h1, h2⟩ := hspan (.x b) (.xx a b hab) (.inr rfl)
      · cases h
      · exact .inl (hmem _ _ rfl h)
      · cases w with
        | x w =>
          rcases hD.1 h2 with rfl | rfl
          · exact .inr ⟨hmem _ _ t2 h1, hmem _ _ rfl h2⟩
          · exact absurd rfl (hD.1 h1)
        | _ => exact (hD.1 h2).elim
    · obtain h | h | ⟨w, h1, h2⟩ := hspan (.xx a b hab) (.x a) (.inl rfl)
      · cases h
      · exact .inl (hmem _ _ rfl h)
      · cases w with
        | x w =>
          rcases hD.1 h1 with rfl | rfl
          · exact absurd rfl (hD.1 h2)
          · exact .inr ⟨hmem _ _ rfl h1, hmem _ _ t2 h2⟩
        | _ => exact (hD.1 h1).elim
  · rintro ⟨a, b⟩ hab
    have hmem (u v : Vertex X Y) (ht : triangleOf (u, v) = some (.inr (a, b))) (h : D.Adj u v) :
        (u, v) ∈ (arcs D).toFinset.filter fun e => triangleOf e = some (.inr (a, b)) :=
      Finset.mem_filter.2 ⟨Set.mem_toFinset.2 h, ht⟩
    have t1 : triangleOf ((.y a, .y b) : Vertex X Y × Vertex X Y) = some (.inr (a, b)) := by
      simp [triangleOf, min_eq_left hab.le, max_eq_right hab.le]
    have t2 : triangleOf ((.y b, .y a) : Vertex X Y × Vertex X Y) = some (.inr (a, b)) := by
      simp [triangleOf, min_eq_right hab.le, max_eq_left hab.le]
    refine three_le_card_of_triangle (ab := (.y a, .y b)) (ba := (.y b, .y a))
      (ac := (.y a, .yy a b hab)) (ca := (.yy a b hab, .y a)) (bc := (.y b, .yy a b hab))
      (cb := (.yy a b hab, .y b)) (by simp [hab.ne, hab.ne']) ?_ ?_ ?_
    · obtain h | h | ⟨w, h1, h2⟩ := hspan (.y a) (.yy a b hab) (.inl rfl)
      · cases h
      · exact .inl (hmem _ _ rfl h)
      · cases w with
        | y w =>
          rcases hD.1 h2 with rfl | rfl
          · exact absurd rfl (hD.1 h1)
          · exact .inr ⟨hmem _ _ t1 h1, hmem _ _ rfl h2⟩
        | _ => exact (hD.1 h2).elim
    · obtain h | h | ⟨w, h1, h2⟩ := hspan (.y b) (.yy a b hab) (.inr rfl)
      · cases h
      · exact .inl (hmem _ _ rfl h)
      · cases w with
        | y w =>
          rcases hD.1 h2 with rfl | rfl
          · exact .inr ⟨hmem _ _ t2 h1, hmem _ _ rfl h2⟩
          · exact absurd rfl (hD.1 h1)
        | _ => exact (hD.1 h2).elim
    · obtain h | h | ⟨w, h1, h2⟩ := hspan (.yy a b hab) (.y a) (.inl rfl)
      · cases h
      · exact .inl (hmem _ _ rfl h)
      · cases w with
        | y w =>
          rcases hD.1 h1 with rfl | rfl
          · exact absurd rfl (hD.1 h2)
          · exact .inr ⟨hmem _ _ rfl h1, hmem _ _ t2 h2⟩
        | _ => exact (hD.1 h1).elim

/-- The arcs of `H` in a directed 2-spanner form an edge dominating set. -/
theorem isEdgeDominating_of_isDirectedSpanner {A : Set (X × Y)} {D : Digraph (Vertex X Y)}
    (hD : IsDirectedSpanner (directedReductionGraph A) D 2) :
    IsEdgeDominating A {e | D.Adj (.x e.1) (.y e.2)} := by
  have hspan := (isDirectedSpanner_two_iff hD.1).1 hD
  refine ⟨fun e he => hD.1 he, ?_⟩
  rintro ⟨x, y⟩ ⟨he, he'⟩
  obtain h | h | ⟨w, h1, h2⟩ := hspan (.x x) (.y y) he
  · cases h
  · exact absurd h he'
  · have h1' := hD.1 h1
    have h2' := hD.1 h2
    cases w with
    | x x' => exact ⟨(x', y), h2, .inr rfl⟩
    | y y' => exact ⟨(x, y'), h1, .inl rfl⟩
    | xx => exact h2'.elim
    | yy => exact h1'.elim

/-- **The reduction for directed graphs**: `H` has an edge dominating set of size at most `K` iff
the directed version of `G(H)` has a 2-spanner with at most
`K + 3 (n_x choose 2) + 3 (n_y choose 2)` arcs. -/
theorem exists_isDirectedSpanner_two_iff [Finite X] [Finite Y] (A : Set (X × Y)) (K : ℕ) :
    (∃ D, IsDirectedSpanner (directedReductionGraph A) D 2 ∧ (arcs D).ncard ≤
      K + 3 * (Nat.card X).choose 2 + 3 * (Nat.card Y).choose 2) ↔
    ∃ A', IsEdgeDominating A A' ∧ A'.ncard ≤ K := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have hfin (D : Digraph (Vertex X Y)) : Finite (arcs D) := by
    have : Finite (Vertex X Y) := by
      let f : Vertex X Y → (X ⊕ Y) ⊕ (X × X) ⊕ (Y × Y)
        | .x i => .inl (.inl i)
        | .y i => .inl (.inr i)
        | .xx i j _ => .inr (.inl (i, j))
        | .yy i j _ => .inr (.inr (i, j))
      refine Finite.of_injective f fun u v h => ?_
      cases u <;> cases v <;> simp_all [f]
    infer_instance
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← card_filter_lt_eq_choose X,
    ← card_filter_lt_eq_choose Y]
  constructor
  · rintro ⟨D, hD, hK⟩
    refine ⟨_, isEdgeDominating_of_isDirectedSpanner hD, ?_⟩
    have := hfin D
    have := Fintype.ofFinite (arcs D)
    rw [ncard_arcs_eq hD.1] at hK
    have h1 := Finset.card_nsmul_le_sum (Finset.univ.filter fun p : X × X => p.1 < p.2) _ 3
      fun p hp => (three_le_card_triangle hD).1 p (Finset.mem_filter.1 hp).2
    have h2 := Finset.card_nsmul_le_sum (Finset.univ.filter fun p : Y × Y => p.1 < p.2) _ 3
      fun p hp => (three_le_card_triangle hD).2 p (Finset.mem_filter.1 hp).2
    simp only [smul_eq_mul] at h1 h2
    omega
  · rintro ⟨A', hA', hK⟩
    obtain ⟨F, hFA, hF, hstar⟩ := exists_starForest hA'
    obtain ⟨r, s, hr, hs, hrs⟩ := exists_orientations hF hstar
    have hle := orientedGraph_le hF.1 r s
    refine ⟨orientedGraph F r s, isDirectedSpanner_orientedGraph hF.1 hr hs hrs, ?_⟩
    have := hfin (orientedGraph F r s)
    have := Fintype.ofFinite (arcs (orientedGraph F r s))
    rw [ncard_arcs_eq hle]
    have h0 := Set.ncard_le_ncard hFA
    have h1 := Finset.sum_le_card_nsmul (Finset.univ.filter fun p : X × X => p.1 < p.2) _ 3
      fun p hp => (card_triangle_orientedGraph_le (A' := F) hr hs).1 p (Finset.mem_filter.1 hp).2
    have h2 := Finset.sum_le_card_nsmul (Finset.univ.filter fun p : Y × Y => p.1 < p.2) _ 3
      fun p hp => (card_triangle_orientedGraph_le (A' := F) hr hs).2 p (Finset.mem_filter.1 hp).2
    simp only [smul_eq_mul] at h1 h2
    have h3 : {e : X × Y | (orientedGraph F r s).Adj (.x e.1) (.y e.2)} = F := rfl
    rw [h3]
    omega

end Reduction

end Peleg1989
