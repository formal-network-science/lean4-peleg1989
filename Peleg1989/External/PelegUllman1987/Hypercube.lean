module

public import Peleg1989.Basic.Cube

/-! # Peleg and Ullman 1987: sparse 3-spanners of the hypercubes

Proof (not necessarily that of the source): the `d`-dimensional cube is the box product of cubes of
dimensions `a` and `b` that differ by at most one. In the box product of `G` and `H`, with a
dominating set `A` of `G` and a dominating set `B` of `H`, join each vertex to a dominating vertex
in each of the two directions, and keep the copies of `H` over `A` and the copies of `G` over `B`:
an edge in one direction is replaced by a detour through a kept copy, which takes three edges. The
dominating sets of the two cubes are Hamming codes with free positions, so that the kept copies have
at most `2 · 2^d` edges. -/

@[expose] public section

namespace External.PelegUllman1987

open Peleg1989 SimpleGraph

section Product

variable {α β : Type*}

/-- The subgraph of the box product of `G` and `H` with the edges in the direction of `G` that join
`(x, y)` to `(p x, y)` or lie over a vertex of `B`, and the edges in the direction of `H` that join
`(x, y)` to `(x, q y)` or lie over a vertex of `A`. -/
def detourGraph (G : SimpleGraph α) (H : SimpleGraph β) (p : α → α) (q : β → β) (A : Set α)
    (B : Set β) : SimpleGraph (α × β) where
  Adj u v := (G.Adj u.1 v.1 ∧ u.2 = v.2 ∧ (v.1 = p u.1 ∨ u.1 = p v.1 ∨ u.2 ∈ B)) ∨
    (H.Adj u.2 v.2 ∧ u.1 = v.1 ∧ (v.2 = q u.2 ∨ u.2 = q v.2 ∨ u.1 ∈ A))
  symm := ⟨by
    rintro ⟨x, y⟩ ⟨x', y'⟩ (⟨h, h', h''⟩ | ⟨h, h', h''⟩)
    · simp only at h h' h''
      subst h'
      exact Or.inl ⟨h.symm, rfl, by tauto⟩
    · simp only at h h' h''
      subst h'
      exact Or.inr ⟨h.symm, rfl, by tauto⟩⟩
  loopless := ⟨by rintro ⟨x, y⟩ (⟨h, -⟩ | ⟨h, -⟩) <;> exact h.ne rfl⟩

variable {G : SimpleGraph α} {H : SimpleGraph β} {p : α → α} {q : β → β} {A : Set α} {B : Set β}

/-- When `p` and `q` send each vertex to a dominating vertex of `A` and of `B`, the graph of detours
is a subgraph of the box product in which a walk of at most three edges joins the ends of every edge
of the product: the edge `(x, y)(x', y)` is replaced by the path
`(x, y), (x, q y), (x', q y), (x', y)`, and similarly in the other direction. -/
theorem exists_walk_detourGraph (hp : ∀ x, p x ∈ A ∧ (x = p x ∨ G.Adj x (p x)))
    (hq : ∀ y, q y ∈ B ∧ (y = q y ∨ H.Adj y (q y))) :
    detourGraph G H p q A B ≤ G □ H ∧
      ∀ u v, (G □ H).Adj u v → ∃ w : (detourGraph G H p q A B).Walk u v, w.length ≤ 3 := by
  have hle : detourGraph G H p q A B ≤ G □ H := by
    rintro u v (⟨h, h', -⟩ | ⟨h, h', -⟩)
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  refine ⟨hle, ?_⟩
  rintro ⟨x, y⟩ ⟨x', y'⟩ (⟨h, h'⟩ | ⟨h, h'⟩)
  · simp only at h h'
    subst h'
    obtain ⟨hB, hy | hy⟩ := hq y
    · have h₁ : (detourGraph G H p q A B).Adj (x, y) (x', y) :=
        Or.inl ⟨h, rfl, Or.inr (Or.inr (hy ▸ hB))⟩
      exact ⟨.cons h₁ .nil, by norm_num⟩
    · have h₁ : (detourGraph G H p q A B).Adj (x, y) (x, q y) := Or.inr ⟨hy, rfl, Or.inl rfl⟩
      have h₂ : (detourGraph G H p q A B).Adj (x, q y) (x', q y) :=
        Or.inl ⟨h, rfl, Or.inr (Or.inr hB)⟩
      have h₃ : (detourGraph G H p q A B).Adj (x', q y) (x', y) :=
        Or.inr ⟨hy.symm, rfl, Or.inr (Or.inl rfl)⟩
      exact ⟨.cons h₁ (.cons h₂ (.cons h₃ .nil)), by norm_num⟩
  · simp only at h h'
    subst h'
    obtain ⟨hA, hx | hx⟩ := hp x
    · have h₁ : (detourGraph G H p q A B).Adj (x, y) (x, y') :=
        Or.inr ⟨h, rfl, Or.inr (Or.inr (hx ▸ hA))⟩
      exact ⟨.cons h₁ .nil, by norm_num⟩
    · have h₁ : (detourGraph G H p q A B).Adj (x, y) (p x, y) := Or.inl ⟨hx, rfl, Or.inl rfl⟩
      have h₂ : (detourGraph G H p q A B).Adj (p x, y) (p x, y') :=
        Or.inr ⟨h, rfl, Or.inr (Or.inr hA)⟩
      have h₃ : (detourGraph G H p q A B).Adj (p x, y') (x, y') :=
        Or.inl ⟨hx.symm, rfl, Or.inr (Or.inl rfl)⟩
      exact ⟨.cons h₁ (.cons h₂ (.cons h₃ .nil)), by norm_num⟩

/-- The graph of detours has at most two edges for each vertex of the product, and the edges of the
copies of `H` over `A` and of the copies of `G` over `B`. -/
theorem ncard_edgeSet_detourGraph_le [Finite α] [Finite β] :
    (detourGraph G H p q A B).edgeSet.ncard ≤
      2 * (Nat.card α * Nat.card β) + A.ncard * H.edgeSet.ncard + B.ncard * G.edgeSet.ncard := by
  let E₁ : Set (Sym2 (α × β)) := (fun u => s(u, (p u.1, u.2))) '' Set.univ
  let E₂ : Set (Sym2 (α × β)) := (fun u => s(u, (u.1, q u.2))) '' Set.univ
  let E₃ : Set (Sym2 (α × β)) := (fun u : α × Sym2 β => u.2.map (Prod.mk u.1)) '' (A ×ˢ H.edgeSet)
  let E₄ : Set (Sym2 (α × β)) :=
    (fun u : β × Sym2 α => u.2.map (fun x => (x, u.1))) '' (B ×ˢ G.edgeSet)
  have hsub : (detourGraph G H p q A B).edgeSet ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ := by
    intro e
    induction e using Sym2.ind with | h u v =>
    obtain ⟨x, y⟩ := u
    obtain ⟨x', y'⟩ := v
    rintro (⟨h, h', h''⟩ | ⟨h, h', h''⟩)
    · simp only at h h' h''
      subst h'
      rcases h'' with rfl | rfl | hy
      · exact Or.inl (Or.inl (Or.inl ⟨(x, y), trivial, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl ⟨(x', y), trivial, Sym2.eq_swap⟩))
      · exact Or.inr ⟨(y, s(x, x')), ⟨hy, h⟩, rfl⟩
    · simp only at h h' h''
      subst h'
      rcases h'' with rfl | rfl | hx
      · exact Or.inl (Or.inl (Or.inr ⟨(x, y), trivial, rfl⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨(x, y'), trivial, Sym2.eq_swap⟩))
      · exact Or.inl (Or.inr ⟨(x, s(y, y')), ⟨hx, h⟩, rfl⟩)
  have h₁ : E₁.ncard ≤ Nat.card α * Nat.card β :=
    (Set.ncard_image_le (Set.toFinite _)).trans_eq (by rw [Set.ncard_univ, Nat.card_prod])
  have h₂ : E₂.ncard ≤ Nat.card α * Nat.card β :=
    (Set.ncard_image_le (Set.toFinite _)).trans_eq (by rw [Set.ncard_univ, Nat.card_prod])
  have h₃ : E₃.ncard ≤ A.ncard * H.edgeSet.ncard :=
    (Set.ncard_image_le (Set.toFinite _)).trans_eq Set.ncard_prod
  have h₄ : E₄.ncard ≤ B.ncard * G.edgeSet.ncard :=
    (Set.ncard_image_le (Set.toFinite _)).trans_eq Set.ncard_prod
  have h₅ := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h₆ := Set.ncard_union_le (E₁ ∪ E₂ ∪ E₃) E₄
  have h₇ := Set.ncard_union_le (E₁ ∪ E₂) E₃
  have h₈ := Set.ncard_union_le E₁ E₂
  omega

end Product

/-- The `(a + b)`-dimensional cube, with `a ≤ b + 1` and `b ≤ a + 1`, has a subgraph with at most
`4 · 2^{a + b}` edges in which a walk of at most three edges joins the ends of every edge of the
cube. -/
theorem exists_spanner_cube_add {a b : ℕ} (hab : a ≤ b + 1) (hba : b ≤ a + 1) :
    ∃ G' ≤ cube (a + b), (∀ x y, (cube (a + b)).Adj x y → ∃ w : G'.Walk x y, w.length ≤ 3) ∧
      G'.edgeSet.ncard ≤ 4 * 2 ^ (a + b) := by
  obtain ⟨A, hA, hA'⟩ := HammingCode.exists_dominating_words a
  obtain ⟨B, hB, hB'⟩ := HammingCode.exists_dominating_words b
  choose p hpA hp using hA'
  choose q hqB hq using hB'
  obtain ⟨hle, hwalk⟩ :=
    exists_walk_detourGraph (G := cube a) (H := cube b)
      (fun x => ⟨hpA x, (hp x).imp id cube_adj_iff.2⟩)
      fun y => ⟨hqB y, (hq y).imp id cube_adj_iff.2⟩
  let e := cubeProdIso a b
  let e' := SimpleGraph.Iso.map e.toEquiv (detourGraph (cube a) (cube b) p q A B)
  refine ⟨(detourGraph (cube a) (cube b) p q A B).map e.toEquiv.toEmbedding, ?_, ?_, ?_⟩
  · rw [SimpleGraph.map_le_iff_le_comap]
    exact fun u v h => e.map_adj_iff.2 (hle h)
  · intro x y hxy
    obtain ⟨w, hw⟩ := hwalk _ _ (e.symm.map_adj_iff.2 hxy)
    have hx : e'.toHom (e.symm x) = x := e.apply_symm_apply x
    have hy : e'.toHom (e.symm y) = y := e.apply_symm_apply y
    exact ⟨(w.map e'.toHom).copy hx hy, by rwa [Walk.length_copy, Walk.length_map]⟩
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
  have key : ∀ {m n k : ℕ}, n ≤ m + 1 → k * (m + 1) ≤ 2 * 2 ^ m →
      k * (cube n).edgeSet.ncard ≤ 2 ^ m * 2 ^ n := by
    intro m n k hn hk
    have h := two_mul_ncard_edgeSet_cube n
    refine Nat.le_of_mul_le_mul_left (c := 2 * (m + 1)) ?_ (by omega)
    calc 2 * (m + 1) * (k * (cube n).edgeSet.ncard)
        = k * (m + 1) * (2 * (cube n).edgeSet.ncard) := by ac_rfl
      _ ≤ 2 * 2 ^ m * ((m + 1) * 2 ^ n) := by rw [h]; gcongr
      _ = 2 * (m + 1) * (2 ^ m * 2 ^ n) := by ac_rfl
  have h₁ := key hba hA
  have h₂ := key hab hB
  have h₃ : (detourGraph (cube a) (cube b) p q A B).edgeSet.ncard ≤ _ :=
    ncard_edgeSet_detourGraph_le
  simp only [Set.ncard_coe_finset, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin] at h₃
  rw [mul_comm (2 ^ b)] at h₂
  rw [pow_add]
  omega

/-- Peleg and Ullman (1987), cited as Lemma 2.10: for every `d ≥ 0` the `d`-dimensional cube has a
3-spanner with fewer than `7 · 2^d` edges. The 3-spanner is given as a subgraph in which a walk of
at most three edges joins the ends of every edge of the cube.

Proof (not necessarily that of the source): with `d = a + b`, where `a` and `b` differ by at most
one, the `d`-dimensional cube is the box product of the cubes of dimensions `a` and `b`, which have
dominating sets `A` and `B` with `|A| (a + 1) ≤ 2 · 2^a` and `|B| (b + 1) ≤ 2 · 2^b`, made from
Hamming codes. The spanner joins each vertex to a dominating vertex in each of the two directions,
with at most `2 · 2^d` edges, and keeps the copies of the cube of dimension `b` over `A` and those
of the cube of dimension `a` over `B`, with at most `2^d` edges in each direction. This gives the
bound `4 · 2^d`. -/
theorem exists_spanner_cube (d : ℕ) :
    ∃ G' ≤ cube d, (∀ x y, (cube d).Adj x y → ∃ w : G'.Walk x y, w.length ≤ 3) ∧
      G'.edgeSet.ncard < 7 * 2 ^ d := by
  obtain ⟨a, b, rfl, hab, hba⟩ : ∃ a b, a + b = d ∧ a ≤ b + 1 ∧ b ≤ a + 1 :=
    ⟨d / 2, d - d / 2, by omega, by omega, by omega⟩
  obtain ⟨G', hle, hG', h⟩ := exists_spanner_cube_add hab hba
  have : 0 < 2 ^ (a + b) := by positivity
  exact ⟨G', hle, hG', by omega⟩

end External.PelegUllman1987
