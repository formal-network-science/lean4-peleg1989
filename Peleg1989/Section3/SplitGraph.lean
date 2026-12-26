module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.Configuration
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.NumberTheory.Bertrand
public import Peleg1989.Section3.StarSpanner

/-! # Section 3: split graphs whose 2-spanners have many edges

Lemma 3.3, with Figures 4 and 5. -/

@[expose] public section

namespace Peleg1989

/-- The split graph of an incidence relation: the points `x ∈ X` form a clique, the elements of `Y`
form an independent set, and `y_i ∈ Y` is connected to all the points `x ∈ L_i`. -/
def splitGraph {X Y : Type*} (L : Y → Set X) : SimpleGraph (X ⊕ Y) :=
  SimpleGraph.fromRel fun
    | .inl _, .inl _ => True
    | .inl x, .inr y => x ∈ L y
    | _, _ => False

/-- The "crossing" edges `E_c` of the split graph: the edges `(x, y)` with `x ∈ X` and `y ∈ Y`. -/
def crossingEdges {X Y : Type*} (L : Y → Set X) : Set (X × Y) := {e | e.1 ∈ L e.2}

section Adjacency

variable {X Y : Type*} {L : Y → Set X}

/-- Two different points of `X` are adjacent. -/
theorem splitGraph_adj_inl_inl {x x' : X} :
    (splitGraph L).Adj (.inl x) (.inl x') ↔ x ≠ x' := by
  simp [splitGraph]

/-- A point `x` is adjacent to `y` when `x ∈ L y`. -/
theorem splitGraph_adj_inl_inr {x : X} {y : Y} :
    (splitGraph L).Adj (.inl x) (.inr y) ↔ x ∈ L y := by
  simp [splitGraph]

/-- An element `y` of `Y` is adjacent to the point `x` when `x ∈ L y`. -/
theorem splitGraph_adj_inr_inl {x : X} {y : Y} :
    (splitGraph L).Adj (.inr y) (.inl x) ↔ x ∈ L y := by
  simp [splitGraph]

/-- No two elements of `Y` are adjacent. -/
theorem not_splitGraph_adj_inr_inr {y y' : Y} : ¬ (splitGraph L).Adj (.inr y) (.inr y') := by
  simp [splitGraph]

end Adjacency

/-- The graph of an incidence relation is split: `X` is a clique and `Y` is an independent set. -/
theorem isSplit_splitGraph {X Y : Type*} (L : Y → Set X) : IsSplit (splitGraph L) := by
  refine ⟨Set.range Sum.inl, Set.range Sum.inr, Set.isCompl_range_inl_range_inr, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ h
    exact splitGraph_adj_inl_inl.2 fun h' => h (congrArg _ h')
  · rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ -
    exact not_splitGraph_adj_inr_inr

/-- The split graph is connected when every element of `Y` has a neighbor in `X`. -/
theorem connected_splitGraph {X Y : Type*} [Nonempty X] {L : Y → Set X}
    (hL : ∀ y, (L y).Nonempty) : (splitGraph L).Connected := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hX : ∀ x : X, (splitGraph L).Reachable (.inl x₀) (.inl x) := fun x => by
    by_cases h : x₀ = x
    · rw [h]
    · exact (splitGraph_adj_inl_inl.2 h).reachable
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨.inl x₀, ?_⟩
  rintro (x | y)
  · exact hX x
  · obtain ⟨x, hx⟩ := hL y
    exact (hX x).trans (splitGraph_adj_inl_inr.2 hx).reachable

/-- When every element of `Y` is connected to `r` points, there are `|Y| r` crossing edges. -/
theorem ncard_crossingEdges_eq {X Y : Type*} [Finite X] [Finite Y] {L : Y → Set X} {r : ℕ}
    (hL : ∀ y, (L y).ncard = r) : (crossingEdges L).ncard = Nat.card Y * r := by
  have := Fintype.ofFinite Y
  let e : crossingEdges L ≃ Σ y, L y :=
    { toFun := fun a => ⟨a.1.2, a.1.1, a.2⟩
      invFun := fun a => ⟨(a.2.1, a.1), a.2.2⟩ }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_sigma]
  simp [Nat.card_coe_set_eq, hL]

/-- A 2-spanner of the split graph includes, for every crossing edge `(x, y)`, either `(x, y)` or
`(x, z)` and `(z, y)` for some `z ∈ X`. -/
theorem IsSpanner.adj_or_exists_of_mem_crossingEdges {X Y : Type*} {L : Y → Set X}
    {G' : SimpleGraph (X ⊕ Y)} (h : IsSpanner (splitGraph L) G' 2) {x : X} {y : Y}
    (hxy : x ∈ L y) :
    G'.Adj (.inl x) (.inr y) ∨ ∃ z, G'.Adj (.inl x) (.inl z) ∧ G'.Adj (.inl z) (.inr y) := by
  obtain ⟨p, hp⟩ := (isSpanner_iff_walk h.1 2).1 h _ _ (splitGraph_adj_inl_inr.2 hxy)
  have hp : p.length ≤ 2 := by exact_mod_cast hp
  match p with
  | .cons h₁ .nil => exact .inl h₁
  | .cons (v := .inl z) h₁ (.cons h₂ .nil) => exact .inr ⟨z, h₁, h₂⟩
  | .cons (v := .inr y') h₁ (.cons h₂ .nil) =>
    exact absurd (h.1 h₂) not_splitGraph_adj_inr_inr
  | .cons _ (.cons _ (.cons _ q)) =>
    simp only [SimpleGraph.Walk.length_cons] at hp
    omega

/-- The claim in the proof of Lemma 3.3: when two different lines have at most one common point, a
2-spanner of the split graph contains a distinct edge for each crossing edge. -/
theorem ncard_crossingEdges_le {X Y : Type*} [Finite X] [Finite Y] {L : Y → Set X}
    (hL : ∀ i j, i ≠ j → (L i ∩ L j).Subsingleton) {G' : SimpleGraph (X ⊕ Y)}
    (h : IsSpanner (splitGraph L) G' 2) :
    (crossingEdges L).ncard ≤ G'.edgeSet.ncard := by
  -- `Z y` is the set of the vertices to which `y` is connected in `G'`.
  let Z : Y → Set X := fun y => {z | G'.Adj (.inl z) (.inr y)}
  have hZL : ∀ y, Z y ⊆ L y := fun y z hz => splitGraph_adj_inl_inr.1 (h.1 hz)
  -- The edge charged to `(x, y)`: itself if `x ∈ Z y`, and an edge `(x, z)`, `z ∈ Z y`, otherwise.
  have key : ∀ e : crossingEdges L, ∃ f ∈ G'.edgeSet,
      (e.1.1 ∈ Z e.1.2 ∧ f = s(.inl e.1.1, .inr e.1.2)) ∨
      (e.1.1 ∉ Z e.1.2 ∧ ∃ z ∈ Z e.1.2, f = s(.inl e.1.1, .inl z)) := by
    rintro ⟨⟨x, y⟩, hxy⟩
    by_cases hx : x ∈ Z y
    · exact ⟨_, hx, .inl ⟨hx, rfl⟩⟩
    · obtain h' | ⟨z, hxz, hz⟩ := h.adj_or_exists_of_mem_crossingEdges hxy
      · exact absurd h' hx
      · exact ⟨_, hxz, .inr ⟨hx, z, hz, rfl⟩⟩
  choose f hf hf' using key
  have hinj : Function.Injective fun e : crossingEdges L => (⟨f e, hf e⟩ : G'.edgeSet) := by
    rintro ⟨⟨x, i⟩, hx⟩ ⟨⟨x', j⟩, hx'⟩ heq
    have heq : f ⟨(x, i), hx⟩ = f ⟨(x', j), hx'⟩ := congrArg Subtype.val heq
    have h₁ := hf' ⟨(x, i), hx⟩
    have h₂ := hf' ⟨(x', j), hx'⟩
    rw [← heq] at h₂
    dsimp only at h₁ h₂
    rcases h₁ with ⟨-, h₁⟩ | ⟨hxZ, z, hz, h₁⟩ <;> rcases h₂ with ⟨-, h₂⟩ | ⟨hxZ', z', hz', h₂⟩ <;>
      rw [h₁] at h₂
    · -- Both edges are charged to themselves.
      simpa using h₂
    · simp at h₂
    · simp at h₂
    · simp only [Sym2.eq_iff, Sum.inl.injEq] at h₂
      by_cases hij : i = j
      · -- `(x, z)` is not charged to another edge `(y_i, x')`.
        subst hij
        rcases h₂ with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · rfl
        · exact absurd hz hxZ'
      · -- If `(x, z)` is charged to `(y_j, x')` then `x, z ∈ L_j`, but `L_i` and `L_j` have only
        -- one common point.
        have hxj : x ∈ L j ∧ z ∈ L j := by
          rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hx', hZL j hz'⟩
          · exact ⟨hZL j hz', hx'⟩
        have hxz : x = z := hL i j hij ⟨hx, hxj.1⟩ ⟨hZL i hz, hxj.2⟩
        exact absurd (hxz ▸ hz) hxZ
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective _ hinj

/-- The split graph of lines with pairwise at most one common point, each with at least one point,
on the vertices `0, …, n - 1`: every 2-spanner requires as many edges as there are crossing
edges. -/
theorem exists_fin_of_lines {X Y : Type*} [Finite X] [Finite Y] [Nonempty X] {L : Y → Set X}
    (hL : ∀ i j, i ≠ j → (L i ∩ L j).Subsingleton) (hne : ∀ y, (L y).Nonempty) {n : ℕ}
    (hn : Nat.card X + Nat.card Y = n) :
    ∃ G : SimpleGraph (Fin n), G.Connected ∧ IsSplit G ∧
      ∀ G', IsSpanner G G' 2 → (crossingEdges L).ncard ≤ G'.edgeSet.ncard := by
  let e : X ⊕ Y ≃ Fin n := Finite.equivFinOfCardEq (by rw [Nat.card_sum, hn])
  let φ : splitGraph L ≃g (splitGraph L).map e := SimpleGraph.Iso.map e _
  refine ⟨(splitGraph L).map e, φ.connected_iff.1 (connected_splitGraph hne), ?_, fun G' h => ?_⟩
  · obtain ⟨A, B, hAB, hA, hB⟩ := isSplit_splitGraph L
    refine ⟨e '' A, e '' B, ?_, ?_, ?_⟩
    · rw [← hAB.compl_eq, Set.image_compl_eq e.bijective]
      exact isCompl_compl
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
      exact φ.map_adj_iff.2 (hA ha hb fun h => hab (congrArg _ h))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab h'
      exact hB ha hb (fun h => hab (congrArg _ h)) (φ.map_adj_iff.1 h')
  · have h' := ncard_crossingEdges_le hL (h.of_iso φ.symm)
    rwa [SimpleGraph.edgeSet_map,
      Set.ncard_image_of_injective _ (Function.Embedding.injective _)] at h'

open scoped LinearAlgebra.Projectivization in
/-- For every prime `q` there is a projective plane of order `q`: `q² + q + 1` points and as many
lines, each with `q + 1` points, and two different lines have at most one common point. -/
theorem exists_projectivePlane_of_prime {q : ℕ} (hq : q.Prime) :
    ∃ (P : Type) (_ : Finite P) (_ : Nonempty P) (L : P → Set P),
      Nat.card P = q ^ 2 + q + 1 ∧ (∀ i j, i ≠ j → (L i ∩ L j).Subsingleton) ∧
        ∀ i, (L i).ncard = q + 1 := by
  classical
  have := Fact.mk hq
  have := Fintype.ofFinite (ℙ (ZMod q) (Fin 3 → ZMod q))
  have hcard : Nat.card (ℙ (ZMod q) (Fin 3 → ZMod q)) = q ^ 2 + q + 1 := by
    rw [Projectivization.card_of_finrank (ZMod q) (Fin 3 → ZMod q) (n := 3) (by simp)]
    simp only [Nat.card_zmod, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have horder : Configuration.ProjectivePlane.order (ℙ (ZMod q) (Fin 3 → ZMod q))
      (ℙ (ZMod q) (Fin 3 → ZMod q)) = q := by
    have h := Configuration.ProjectivePlane.card_points (ℙ (ZMod q) (Fin 3 → ZMod q))
      (ℙ (ZMod q) (Fin 3 → ZMod q))
    rw [← Nat.card_eq_fintype_card, hcard] at h
    nlinarith
  refine ⟨ℙ (ZMod q) (Fin 3 → ZMod q), inferInstance, inferInstance, fun l => {p | p ∈ l}, hcard,
    ?_, fun l => ?_⟩
  · rintro i j hij p ⟨hpi, hpj⟩ p' ⟨hpi', hpj'⟩
    exact (Configuration.Nondegenerate.eq_or_eq (l₁ := i) (l₂ := j) hpi hpi' hpj
      hpj').resolve_right hij
  · rw [← Nat.card_coe_set_eq]
    exact (Configuration.ProjectivePlane.pointCount_eq _ l).trans (by rw [horder])

/-- The construction of the proof of Lemma 3.3: for any prime `q` there is a split graph with
`n = 2 (q² + q + 1)` vertices, from a projective plane of order `q`, for which every 2-spanner
requires `|E_c| = q³ + 2q² + 2q + 1` edges. -/
theorem exists_splitGraph_of_prime {q : ℕ} (hq : q.Prime) :
    ∃ G : SimpleGraph (Fin (2 * (q ^ 2 + q + 1))), G.Connected ∧ IsSplit G ∧
      ∀ G', IsSpanner G G' 2 → q ^ 3 + 2 * q ^ 2 + 2 * q + 1 ≤ G'.edgeSet.ncard := by
  obtain ⟨P, _, _, L, hcard, hL, hr⟩ := exists_projectivePlane_of_prime hq
  obtain ⟨G, hG, hs, hG'⟩ := exists_fin_of_lines hL
    (fun y => (Set.ncard_pos).1 (by rw [hr y]; omega)) (n := 2 * (q ^ 2 + q + 1))
    (by rw [hcard]; ring)
  refine ⟨G, hG, hs, fun G' h => le_of_eq_of_le ?_ (hG' G' h)⟩
  -- `|E_c| = m (q + 1)`
  rw [ncard_crossingEdges_eq hr, hcard]
  ring

/-- Bertrand's postulate gives a prime `q` with `√n / 4 < q ≤ √n / 2`, for `n ≥ 16`. -/
theorem exists_prime_sqrt {n : ℕ} (hn : 16 ≤ n) :
    ∃ q : ℕ, q.Prime ∧ n < (4 * q) ^ 2 ∧ (2 * q) ^ 2 ≤ n := by
  have h₁ : 4 ≤ n.sqrt := Nat.le_sqrt.2 (by omega)
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (n.sqrt / 4) (by omega)
  refine ⟨q, hq, ?_, ?_⟩
  · rw [sq]
    exact Nat.sqrt_lt.1 (by omega)
  · rw [sq]
    exact Nat.le_sqrt.1 (by omega)

/-- **Lemma 3.3** (`lem:3.3`). There exist infinitely many `n`-vertex chordal graphs `G = (V, E)`
for which every 2-spanner requires `Ω(n^{1.5})` edges. They are split graphs, and there is one,
connected, for every large `n`. The paper extends the construction to general `n` by a prime
`√n / 4 < q < √n / 2` and does not say where the further vertices go. Here `q ≤ √n / 2`, and each
further vertex is joined to one point of `X`. -/
theorem lemma3_3 : ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ IsSplit G ∧ IsChordal G ∧
      ∀ G', IsSpanner G G' 2 → c * (n : ℝ) ^ (1.5 : ℝ) ≤ G'.edgeSet.ncard := by
  refine ⟨1 / 64, by norm_num, 16, fun n hn => ?_⟩
  obtain ⟨q, hq, hlt, hle⟩ := exists_prime_sqrt hn
  obtain ⟨P, _, ⟨x₀⟩, L, hcard, hL, hr⟩ := exists_projectivePlane_of_prime hq
  have : Nonempty P := ⟨x₀⟩
  -- The `n - 2 (q² + q + 1)` further vertices are joined to one point `x₀`.
  let L' : P ⊕ Fin (n - 2 * (q ^ 2 + q + 1)) → Set P := Sum.elim L fun _ => {x₀}
  have hL' : ∀ i j, i ≠ j → (L' i ∩ L' j).Subsingleton := by
    rintro (i | i) (j | j) hij
    · exact hL i j fun h => hij (congrArg _ h)
    · exact Set.subsingleton_singleton.anti Set.inter_subset_right
    · exact Set.subsingleton_singleton.anti Set.inter_subset_left
    · exact Set.subsingleton_singleton.anti Set.inter_subset_left
  have hne : ∀ y, (L' y).Nonempty := by
    rintro (i | i)
    · exact (Set.ncard_pos).1 (by change 0 < (L i).ncard; rw [hr i]; omega)
    · exact Set.singleton_nonempty _
  have h2n : 2 * (q ^ 2 + q + 1) ≤ n := by
    have := hq.two_le
    nlinarith
  obtain ⟨G, hG, hs, hG'⟩ := exists_fin_of_lines hL' hne (n := n) (by
    rw [Nat.card_sum, hcard, Nat.card_fin]
    omega)
  refine ⟨G, hG, hs, isChordal_of_isSplit hs, fun G' h => ?_⟩
  -- The crossing edges of the plane are among the crossing edges.
  have hE : (crossingEdges L).ncard ≤ (crossingEdges L').ncard :=
    Set.ncard_le_ncard_of_injOn (fun e => (e.1, .inl e.2)) (fun e he => he)
      (fun e _ e' _ hee' => by
        simp only [Prod.mk.injEq, Sum.inl.injEq] at hee'
        exact Prod.ext hee'.1 hee'.2)
  rw [ncard_crossingEdges_eq hr, hcard] at hE
  have hE' : ((q : ℝ) ^ 2 + q + 1) * (q + 1) ≤ G'.edgeSet.ncard := by
    exact_mod_cast hE.trans (hG' G' h)
  have hsq : √(n : ℝ) ≤ 4 * q := by
    rw [Real.sqrt_le_left (by positivity)]
    exact_mod_cast hlt.le
  have hn' : (n : ℝ) ≤ (4 * q) ^ 2 := by exact_mod_cast hlt.le
  have hq0 : (0 : ℝ) ≤ q := q.cast_nonneg
  calc 1 / 64 * (n : ℝ) ^ (1.5 : ℝ) = 1 / 64 * (n * √n) := by rw [natCast_rpow_three_halves]
    _ ≤ 1 / 64 * ((4 * q) ^ 2 * (4 * q)) := by gcongr
    _ = (q : ℝ) ^ 3 := by ring
    _ ≤ ((q : ℝ) ^ 2 + q + 1) * (q + 1) := by nlinarith [mul_nonneg hq0 hq0]
    _ ≤ _ := hE'

/-! ### Figures 4 and 5 -/

/-- The lines of Figure 4, the case `q = 1`: three points, and three lines `L_1 = {x_1, x_2}`,
`L_2 = {x_1, x_3}`, `L_3 = {x_2, x_3}`, with the indices from 0. -/
def figure4Lines : Fin 3 → Set (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]

/-- The graph of Figure 5: the edges `x_1 y_1`, `x_2 y_3`, `x_3 y_2`, `x_3 y_3`, `x_1 x_2`,
`x_1 x_3`. -/
def figure5 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  SimpleGraph.fromEdgeSet {s(.inl 0, .inr 0), s(.inl 1, .inr 2), s(.inl 2, .inr 1),
    s(.inl 2, .inr 2), s(.inl 0, .inl 1), s(.inl 0, .inl 2)}

/-- **Figures 4 and 5** (`fig:5`). The graph of Figure 5 is a 2-spanner of the split graph of
Figure 4, with as many edges as there are crossing edges, 6: the least number. -/
theorem figure5_isSpanner : IsSpanner (splitGraph figure4Lines) figure5 2 ∧
    figure5.edgeSet.ncard = 6 ∧ (crossingEdges figure4Lines).ncard = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · have hle : figure5 ≤ splitGraph figure4Lines := by
      rw [figure5, SimpleGraph.fromEdgeSet_le]
      refine Set.sdiff_subset.trans ?_
      simp [Set.insert_subset_iff, splitGraph, figure4Lines]
    have key : ∀ u v, (splitGraph figure4Lines).Adj u v →
        figure5.Adj u v ∨ ∃ w, figure5.Adj u w ∧ figure5.Adj w v := by
      simp only [Sum.forall, splitGraph, figure4Lines, figure5]
      simp [Fin.forall_fin_succ]
    refine (isSpanner_iff_walk hle 2).2 fun u v huv => ?_
    rcases key u v huv with h | ⟨w, h₁, h₂⟩
    · exact ⟨h.toWalk, by simp⟩
    · exact ⟨.cons h₁ h₂.toWalk, by norm_num⟩
  · have : figure5.edgeSet = (({s(.inl 0, .inr 0), s(.inl 1, .inr 2), s(.inl 2, .inr 1),
        s(.inl 2, .inr 2), s(.inl 0, .inl 1), s(.inl 0, .inl 2)} :
          Finset (Sym2 (Fin 3 ⊕ Fin 3))) : Set (Sym2 (Fin 3 ⊕ Fin 3))) := by
      rw [figure5, SimpleGraph.edgeSet_fromEdgeSet]
      ext e
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, and_iff_left_iff_imp]
      rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    rw [this, Set.ncard_coe_finset]
    decide
  · rw [ncard_crossingEdges_eq (r := 2), Nat.card_fin]
    intro y
    fin_cases y <;> exact Set.ncard_pair (by decide)

end Peleg1989
