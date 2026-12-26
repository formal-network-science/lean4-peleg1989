module

public import Peleg1989.External.GareyJohnson1979.EdgeDominatingSet
public import Peleg1989.Section2.Spanner
import Mathlib.Data.Set.Card.Arithmetic

/-! # Section 2: the reduction of Theorem 2.2

The graph `G(H)` of a bipartite graph `H = (X, Y, A)`, its normal subset `N`, and the
correspondence between the normal solutions of the 2-spanner problem on `G(H)` and the edge
dominating sets of `H`, with Figures 1, 2 and 3. -/

@[expose] public section

namespace Peleg1989

open External.GareyJohnson1979

section Reduction

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- The vertices of `G(H)`: `X`, `Y`, a vertex `x_{ij}` for every pair `x_i, x_j` of vertices of `X`
with `i < j`, and similarly for the vertices in `Y`. -/
inductive Vertex (X Y : Type*) [LT X] [LT Y]
  | x (i : X)
  | y (i : Y)
  | xx (i j : X) (h : i < j)
  | yy (i j : Y) (h : i < j)

/-- The normal subset `N` of `E_{xy}`: the edges `(x_i, x_j)` and `(x_i, x_{ij})` for `i < j`, and
similarly for `Y`. -/
def normalSet (X Y : Type*) [LT X] [LT Y] : Set (Sym2 (Vertex X Y)) :=
  {e | (∃ i j : X, ∃ h : i < j, e = s(.x i, .x j) ∨ e = s(.x i, .xx i j h)) ∨
    ∃ i j : Y, ∃ h : i < j, e = s(.y i, .y j) ∨ e = s(.y i, .yy i j h)}

/-- The edges `E_{xy}` of `G(H)` that do not come from `H`: the edges `(x_i, x_j)`, `(x_i, x_{ij})`
and `(x_j, x_{ij})` for `i < j`, and similarly for `Y`. -/
def triangleSet (X Y : Type*) [LT X] [LT Y] : Set (Sym2 (Vertex X Y)) :=
  normalSet X Y ∪ {e | (∃ i j : X, ∃ h : i < j, e = s(.x j, .xx i j h)) ∨
    ∃ i j : Y, ∃ h : i < j, e = s(.y j, .yy i j h)}

/-- The edges of `G(H)` that come from a set `A` of edges of `H`. -/
def crossSet (A : Set (X × Y)) : Set (Sym2 (Vertex X Y)) :=
  (fun e : X × Y => s(Vertex.x e.1, Vertex.y e.2)) '' A

/-- The graph `G(H) = (V, E)`, with `E = A ∪ E_{xy}`. -/
def reductionGraph (A : Set (X × Y)) : SimpleGraph (Vertex X Y) :=
  SimpleGraph.fromEdgeSet (crossSet A ∪ triangleSet X Y)

/-- The subgraph of `G(H)` with the edges `N ∪ A'`: the normal solutions of the 2-spanner problem
are those of this form. -/
def normalGraph (A' : Set (X × Y)) : SimpleGraph (Vertex X Y) :=
  SimpleGraph.fromEdgeSet (crossSet A' ∪ normalSet X Y)

/-! #### The edges of `G(H)` -/

section Membership

variable {A : Set (X × Y)} {i j k l : X} {a b c d : Y}

@[simp]
private theorem mem_crossSet_xy : s(Vertex.x i, Vertex.y a) ∈ crossSet A ↔ (i, a) ∈ A := by
  constructor
  · rintro ⟨⟨k, c⟩, hkc, h⟩
    simp only [Sym2.eq_iff, Vertex.x.injEq, Vertex.y.injEq, reduceCtorEq, and_self,
      or_false] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hkc
  · exact fun h => ⟨(i, a), h, rfl⟩

private theorem mem_normalSet_xx : s(Vertex.x i, Vertex.x j) ∈ normalSet X Y ↔ i ≠ j := by
  constructor
  · rintro (⟨k, l, h, e | e⟩ | ⟨k, l, h, e | e⟩)
    · simp only [Sym2.eq_iff, Vertex.x.injEq] at e
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h.ne, h.ne']
    all_goals simp at e
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · exact .inl ⟨i, j, h, .inl rfl⟩
    · exact .inl ⟨j, i, h, .inl Sym2.eq_swap⟩

private theorem mem_normalSet_yy : s(Vertex.y a, Vertex.y b) ∈ normalSet X Y ↔ a ≠ b := by
  constructor
  · rintro (⟨k, l, h, e | e⟩ | ⟨k, l, h, e | e⟩)
    · simp at e
    · simp at e
    · simp only [Sym2.eq_iff, Vertex.y.injEq] at e
      rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h.ne, h.ne']
    · simp at e
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · exact .inr ⟨a, b, h, .inl rfl⟩
    · exact .inr ⟨b, a, h, .inl Sym2.eq_swap⟩

/-- The edges of `E_{xy}` at the vertices `x_{ij}` are the two sides of the triangle. -/
private theorem mem_triangleSet_xx_left {h : k < l} {v : Vertex X Y} :
    s(v, Vertex.xx k l h) ∈ triangleSet X Y ↔ v = .x k ∨ v = .x l := by
  constructor
  · rintro ((⟨i, j, h, e | e⟩ | ⟨i, j, h, e | e⟩) | (⟨i, j, h, e⟩ | ⟨i, j, h, e⟩)) <;>
      simp_all
  · rintro (rfl | rfl)
    · exact .inl (.inl ⟨k, l, h, .inr rfl⟩)
    · exact .inr (.inl ⟨k, l, h, rfl⟩)

private theorem mem_triangleSet_yy_left {h : c < d} {v : Vertex X Y} :
    s(v, Vertex.yy c d h) ∈ triangleSet X Y ↔ v = .y c ∨ v = .y d := by
  constructor
  · rintro ((⟨i, j, h, e | e⟩ | ⟨i, j, h, e | e⟩) | (⟨i, j, h, e⟩ | ⟨i, j, h, e⟩)) <;>
      simp_all
  · rintro (rfl | rfl)
    · exact .inl (.inr ⟨c, d, h, .inr rfl⟩)
    · exact .inr (.inr ⟨c, d, h, rfl⟩)

private theorem not_mem_triangleSet_xy : s(Vertex.x i, Vertex.y a) ∉ triangleSet X Y := by
  rintro ((⟨i, j, h, e | e⟩ | ⟨i, j, h, e | e⟩) | (⟨i, j, h, e⟩ | ⟨i, j, h, e⟩)) <;>
    simp at e

private theorem normalSet_subset_triangleSet : normalSet X Y ⊆ triangleSet X Y :=
  Set.subset_union_left

end Membership

/-! #### The triangles of `G(H)`

`E_{xy}` is the union of the edge-disjoint triangles `{x_i, x_j, x_{ij}}` and `{y_i, y_j, y_{ij}}`,
`i < j`, and `N` consists of two edges of each. -/

section Triangles

/-- The pairs `i < j` of vertices of `X` and of vertices of `Y`, which name the triangles. -/
private abbrev Pairs (X Y : Type*) [LT X] [LT Y] : Type _ :=
  {p : X × X // p.1 < p.2} ⊕ {p : Y × Y // p.1 < p.2}

/-- The two edges of `N` in a triangle: `(x_i, x_j)` and `(x_i, x_{ij})`. -/
private def normalPart : Pairs X Y → Set (Sym2 (Vertex X Y))
  | .inl p => {s(.x p.1.1, .x p.1.2), s(.x p.1.1, .xx p.1.1 p.1.2 p.2)}
  | .inr p => {s(.y p.1.1, .y p.1.2), s(.y p.1.1, .yy p.1.1 p.1.2 p.2)}

/-- The three edges of a triangle. -/
private def triangle : Pairs X Y → Set (Sym2 (Vertex X Y))
  | .inl p => {s(.x p.1.1, .x p.1.2), s(.x p.1.1, .xx p.1.1 p.1.2 p.2),
      s(.x p.1.2, .xx p.1.1 p.1.2 p.2)}
  | .inr p => {s(.y p.1.1, .y p.1.2), s(.y p.1.1, .yy p.1.1 p.1.2 p.2),
      s(.y p.1.2, .yy p.1.1 p.1.2 p.2)}

private theorem normalSet_eq_iUnion : normalSet X Y = ⋃ p : Pairs X Y, normalPart p := by
  ext e
  simp only [normalSet, Set.mem_ofPred_eq, Set.mem_iUnion, Sum.exists, Subtype.exists, Prod.exists,
    normalPart, Set.mem_insert_iff, Set.mem_singleton_iff]

private theorem triangleSet_eq_iUnion : triangleSet X Y = ⋃ p : Pairs X Y, triangle p := by
  ext e
  simp only [triangleSet, normalSet, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Sum.exists,
    Subtype.exists, Prod.exists, triangle, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ((⟨i, j, h, e | e⟩ | ⟨i, j, h, e | e⟩) | (⟨i, j, h, e⟩ | ⟨i, j, h, e⟩))
    exacts [.inl ⟨i, j, h, .inl e⟩, .inl ⟨i, j, h, .inr (.inl e)⟩, .inr ⟨i, j, h, .inl e⟩,
      .inr ⟨i, j, h, .inr (.inl e)⟩, .inl ⟨i, j, h, .inr (.inr e)⟩, .inr ⟨i, j, h, .inr (.inr e)⟩]
  · rintro (⟨i, j, h, e | e | e⟩ | ⟨i, j, h, e | e | e⟩)
    exacts [.inl (.inl ⟨i, j, h, .inl e⟩), .inl (.inl ⟨i, j, h, .inr e⟩), .inr (.inl ⟨i, j, h, e⟩),
      .inl (.inr ⟨i, j, h, .inl e⟩), .inl (.inr ⟨i, j, h, .inr e⟩), .inr (.inr ⟨i, j, h, e⟩)]

private theorem normalPart_subset_triangle (p : Pairs X Y) : normalPart p ⊆ triangle p := by
  rcases p with p | p <;> simp [normalPart, triangle, Set.insert_subset_iff]

/-- No edge of `E_{xy}` is in two of the triangles. -/
private theorem pairwise_disjoint_triangle :
    Pairwise (Function.onFun Disjoint (triangle : Pairs X Y → Set (Sym2 (Vertex X Y)))) := by
  intro p q hpq
  rw [Function.onFun, Set.disjoint_left]
  intro e hp hq
  apply hpq
  rcases p with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩ <;> rcases q with ⟨⟨k, l⟩, hkl⟩ | ⟨⟨k, l⟩, hkl⟩ <;>
    simp only [triangle, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq hij hkl <;>
    rcases hp with rfl | rfl | rfl <;> simp only [Sym2.eq_iff, Vertex.x.injEq, Vertex.y.injEq,
      Vertex.xx.injEq, Vertex.yy.injEq, reduceCtorEq, and_false, false_and, or_false, false_or]
      at hq
  all_goals first
    | (obtain ⟨-, rfl, rfl⟩ := hq; rfl; done)
    | (obtain ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ := hq <;> rfl)
    | (obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hq
       · rfl
       · exact absurd hij hkl.asymm)

private theorem ncard_normalPart (p : Pairs X Y) : (normalPart p).ncard = 2 := by
  rcases p with p | p <;> exact Set.ncard_pair (by simp)

private theorem ncard_triangle (p : Pairs X Y) : (triangle p).ncard = 3 := by
  rcases p with ⟨p, hp⟩ | ⟨p, hp⟩ <;>
    exact Set.ncard_eq_three.2 ⟨_, _, _, by simp, by simp, by simp [hp.ne], rfl⟩

/-- There are `n (n - 1) / 2` pairs `i < j` among `n` vertices. -/
private theorem two_mul_card_lt (Z : Type*) [LinearOrder Z] [Finite Z] :
    2 * Nat.card {p : Z × Z // p.1 < p.2} = Nat.card Z * (Nat.card Z - 1) := by
  classical
  have := Fintype.ofFinite Z
  have h₁ : (Finset.univ : Finset Z).offDiag =
      Finset.univ.filter (fun p : Z × Z => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Z × Z => p.2 < p.1) := by
    ext p
    simp [lt_or_lt_iff_ne]
  have h₂ : (Finset.univ.filter fun p : Z × Z => p.2 < p.1).card =
      (Finset.univ.filter fun p : Z × Z => p.1 < p.2).card :=
    Finset.card_equiv (Equiv.prodComm Z Z) (by simp)
  have h₃ := congrArg Finset.card h₁
  rw [Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun p _ h => h.asymm), h₂, Finset.offDiag_card,
    Finset.card_univ] at h₃
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.mul_sub_one]
  omega

private theorem finite_triangle (p : Pairs X Y) : (triangle p).Finite :=
  Set.finite_of_ncard_pos (by rw [ncard_triangle]; norm_num)

private theorem finite_normalPart (p : Pairs X Y) : (normalPart p).Finite :=
  (finite_triangle p).subset (normalPart_subset_triangle p)

private theorem pairwise_disjoint_normalPart :
    Pairwise (Function.onFun Disjoint (normalPart : Pairs X Y → Set (Sym2 (Vertex X Y)))) :=
  fun p q hpq => (pairwise_disjoint_triangle hpq).mono (normalPart_subset_triangle p)
    (normalPart_subset_triangle q)

variable [Finite X] [Finite Y]

private theorem two_mul_card_pairs : 2 * Nat.card (Pairs X Y) =
    Nat.card X * (Nat.card X - 1) + Nat.card Y * (Nat.card Y - 1) := by
  rw [Nat.card_sum, mul_add, two_mul_card_lt, two_mul_card_lt]

private theorem finite_triangleSet : (triangleSet X Y).Finite := by
  rw [triangleSet_eq_iUnion]
  exact Set.finite_iUnion finite_triangle

private theorem finite_crossSet (A : Set (X × Y)) : (crossSet A).Finite :=
  Set.Finite.image _ A.toFinite

/-- `|N| = n_x (n_x - 1) + n_y (n_y - 1)`: `N` has two edges for every pair `i < j`. -/
theorem ncard_normalSet : (normalSet X Y).ncard =
    Nat.card X * (Nat.card X - 1) + Nat.card Y * (Nat.card Y - 1) := by
  have := Fintype.ofFinite (Pairs X Y)
  rw [normalSet_eq_iUnion, Set.ncard_iUnion_of_finite finite_normalPart
    pairwise_disjoint_normalPart, finsum_eq_sum_of_fintype, ← two_mul_card_pairs]
  simp [ncard_normalPart, mul_comm]

/-- `E_{xy}` has three edges for every pair `i < j`, two of them in `N`. -/
theorem two_mul_ncard_triangleSet :
    2 * (triangleSet X Y).ncard = 3 * (normalSet X Y).ncard := by
  have := Fintype.ofFinite (Pairs X Y)
  rw [ncard_normalSet, ← two_mul_card_pairs, triangleSet_eq_iUnion,
    Set.ncard_iUnion_of_finite finite_triangle pairwise_disjoint_triangle,
    finsum_eq_sum_of_fintype]
  simp only [ncard_triangle, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    Nat.card_eq_fintype_card]
  ring

/-- A set of edges that has two edges of every triangle has at least `|N|` edges, because the
triangles are edge-disjoint and `N` has exactly two edges of each. -/
private theorem ncard_normalSet_le {B : Set (Sym2 (Vertex X Y))} (hB : B.Finite)
    (h : ∀ p : Pairs X Y, 2 ≤ (B ∩ triangle p).ncard) : (normalSet X Y).ncard ≤ B.ncard := by
  have := Fintype.ofFinite (Pairs X Y)
  calc (normalSet X Y).ncard = ∑ p : Pairs X Y, (normalPart p).ncard := by
        rw [normalSet_eq_iUnion, Set.ncard_iUnion_of_finite finite_normalPart
          pairwise_disjoint_normalPart, finsum_eq_sum_of_fintype]
    _ ≤ ∑ p : Pairs X Y, (B ∩ triangle p).ncard :=
        Finset.sum_le_sum fun p _ => (ncard_normalPart p).trans_le (h p)
    _ = (⋃ p : Pairs X Y, B ∩ triangle p).ncard := by
        rw [Set.ncard_iUnion_of_finite (fun p => (finite_triangle p).inter_of_right B)
          (fun p q hpq => (pairwise_disjoint_triangle hpq).mono Set.inter_subset_right
            Set.inter_subset_right), finsum_eq_sum_of_fintype]
    _ ≤ B.ncard := Set.ncard_le_ncard (Set.iUnion_subset fun _ => Set.inter_subset_left) hB

end Triangles

private theorem ncard_crossSet (A : Set (X × Y)) : (crossSet A).ncard = A.ncard :=
  Set.ncard_image_of_injective _ fun e f h => by
    simpa [Sym2.eq_iff, Prod.ext_iff] using h

private theorem disjoint_crossSet_triangleSet (A : Set (X × Y)) :
    Disjoint (crossSet A) (triangleSet X Y) := by
  rw [Set.disjoint_left]
  rintro _ ⟨e, -, rfl⟩
  exact not_mem_triangleSet_xy

/-- The edges of `N ∪ A'` are the elements of this set: it contains no loop. -/
private theorem edgeSet_normalGraph (A' : Set (X × Y)) :
    (normalGraph A').edgeSet = crossSet A' ∪ normalSet X Y := by
  rw [normalGraph, SimpleGraph.edgeSet_fromEdgeSet]
  refine sdiff_eq_left.2 (Set.disjoint_left.2 ?_)
  rintro _ (⟨e, -, rfl⟩ | ⟨i, j, h, rfl | rfl⟩ | ⟨i, j, h, rfl | rfl⟩)
  · simp
  · simpa using h.ne
  · simp
  · simpa using h.ne
  · simp

/-- `|N| = n_x (n_x - 1) + n_y (n_y - 1)`, and the edges of `A'` are not in `N`. -/
theorem ncard_edgeSet_normalGraph [Finite X] [Finite Y] (A' : Set (X × Y)) :
    (normalGraph A').edgeSet.ncard = A'.ncard + Nat.card X * (Nat.card X - 1) +
      Nat.card Y * (Nat.card Y - 1) := by
  rw [edgeSet_normalGraph, Set.ncard_union_eq
    ((disjoint_crossSet_triangleSet A').mono_right normalSet_subset_triangleSet)
    (finite_crossSet A') (finite_triangleSet.subset normalSet_subset_triangleSet),
    ncard_crossSet, ncard_normalSet, add_assoc]

/-- A set `E'` of edges is a 2-spanner of `G` iff for every edge `(u, v) ∈ E \ E'` there is a vertex
`w` such that `(u, w), (w, v) ∈ E'`. -/
theorem isSpanner_two_iff {V : Type*} {G G' : SimpleGraph V} (hG : G' ≤ G) :
    IsSpanner G G' 2 ↔ ∀ u v, G.Adj u v → ¬ G'.Adj u v → ∃ w, G'.Adj u w ∧ G'.Adj w v := by
  rw [isSpanner_iff_walk hG]
  constructor
  · intro h u v huv huv'
    obtain ⟨p, hp⟩ := h u v huv
    have hp : p.length ≤ 2 := by exact_mod_cast hp
    match p, hp with
    | .nil, _ => exact absurd rfl huv.ne
    | .cons h₁ .nil, _ => exact absurd h₁ huv'
    | .cons h₁ (.cons h₂ .nil), _ => exact ⟨_, h₁, h₂⟩
    | .cons h₁ (.cons h₂ (.cons h₃ p)), hp =>
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega
  · intro h u v huv
    by_cases huv' : G'.Adj u v
    · exact ⟨huv'.toWalk, by simp⟩
    · obtain ⟨w, h₁, h₂⟩ := h u v huv huv'
      exact ⟨.cons h₁ h₂.toWalk, by simp⟩

/-! #### Adjacency in `G(H)` and in `N ∪ A'` -/

section Adjacency

variable {A : Set (X × Y)}

private theorem reductionGraph_adj_xy {i : X} {a : Y} :
    (reductionGraph A).Adj (.x i) (.y a) ↔ (i, a) ∈ A := by
  simp [reductionGraph, not_mem_triangleSet_xy]

private theorem normalGraph_adj_xy {i : X} {a : Y} :
    (normalGraph A).Adj (.x i) (.y a) ↔ (i, a) ∈ A := by
  have h : s(Vertex.x i, Vertex.y a) ∉ normalSet X Y :=
    fun h => not_mem_triangleSet_xy (normalSet_subset_triangleSet h)
  simp [normalGraph, h]

private theorem normalGraph_adj_xx {i j : X} (h : i ≠ j) :
    (normalGraph A).Adj (.x i) (.x j) :=
  ⟨.inr (mem_normalSet_xx.2 h), by simpa using h⟩

private theorem normalGraph_adj_yy {i j : Y} (h : i ≠ j) :
    (normalGraph A).Adj (.y i) (.y j) :=
  ⟨.inr (mem_normalSet_yy.2 h), by simpa using h⟩

private theorem normalGraph_adj_xx_left {i j : X} (h : i < j) :
    (normalGraph A).Adj (.x i) (.xx i j h) :=
  ⟨.inr (.inl ⟨i, j, h, .inr rfl⟩), by simp⟩

private theorem normalGraph_adj_yy_left {i j : Y} (h : i < j) :
    (normalGraph A).Adj (.y i) (.yy i j h) :=
  ⟨.inr (.inr ⟨i, j, h, .inr rfl⟩), by simp⟩

private theorem normalGraph_le {A' : Set (X × Y)} (hA : A' ⊆ A) :
    normalGraph A' ≤ reductionGraph A :=
  SimpleGraph.fromEdgeSet_mono
    (Set.union_subset_union (Set.image_mono hA) normalSet_subset_triangleSet)

/-- The edges of `E_{xy}` outside `N` are the edges `(x_j, x_{ij})`, and `x_i` joins their endpoints
in `N`. So `N ∪ A'` is a 2-spanner of `G(H)` as soon as the endpoints of every edge in `A \ A'` have
a common neighbour in `N ∪ A'`. -/
private theorem isSpanner_normalGraph_iff_cross {A' : Set (X × Y)} (hA : A' ⊆ A) :
    IsSpanner (reductionGraph A) (normalGraph A') 2 ↔ ∀ i a, (i, a) ∈ A → (i, a) ∉ A' →
      ∃ w, (normalGraph A').Adj (.x i) w ∧ (normalGraph A').Adj w (.y a) := by
  rw [isSpanner_two_iff (normalGraph_le hA)]
  constructor
  · exact fun h i a hia hia' => h _ _ (reductionGraph_adj_xy.2 hia)
      (fun h' => hia' (normalGraph_adj_xy.1 h'))
  · intro h
    -- the condition is symmetric in the endpoints, so an edge may be read in either direction
    have key : ∀ e ∈ crossSet A ∪ triangleSet X Y, ∃ u v, e = s(u, v) ∧
        (¬ (normalGraph A').Adj u v →
          ∃ w, (normalGraph A').Adj u w ∧ (normalGraph A').Adj w v) := by
      rintro _ (⟨⟨i, a⟩, hia, rfl⟩ | (⟨i, j, hij, rfl | rfl⟩ | ⟨i, j, hij, rfl | rfl⟩) |
        (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)) <;> refine ⟨_, _, rfl, fun hn => ?_⟩
      · exact h i a hia fun h' => hn (normalGraph_adj_xy.2 h')
      · exact absurd (normalGraph_adj_xx hij.ne) hn
      · exact absurd (normalGraph_adj_xx_left hij) hn
      · exact absurd (normalGraph_adj_yy hij.ne) hn
      · exact absurd (normalGraph_adj_yy_left hij) hn
      · exact ⟨_, normalGraph_adj_xx hij.ne', normalGraph_adj_xx_left hij⟩
      · exact ⟨_, normalGraph_adj_yy hij.ne', normalGraph_adj_yy_left hij⟩
    rintro u v ⟨huv, -⟩ hn
    obtain ⟨u', v', e, h'⟩ := key _ huv
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h' hn
    · obtain ⟨w, h₁, h₂⟩ := h' fun h => hn h.symm
      exact ⟨w, h₂.symm, h₁.symm⟩

end Adjacency

/-- A vertex joined to both endpoints of an edge `(x_i, y_a)` by edges of `G(H)` is an `x_k` or a
`y_c`, because `x_i` and `y_a` have no common neighbour among the vertices `x_{kl}` and
`y_{kl}`. -/
private theorem eq_of_adj_of_adj {A : Set (X × Y)} {i : X} {a : Y} {w : Vertex X Y}
    (h₁ : (reductionGraph A).Adj (.x i) w) (h₂ : (reductionGraph A).Adj w (.y a)) :
    (∃ k, k ≠ i ∧ w = .x k) ∨ ∃ c, c ≠ a ∧ w = .y c := by
  rcases w with k | c | ⟨k, l, h⟩ | ⟨k, l, h⟩
  · exact .inl ⟨k, fun h => h₁.ne (by rw [h]), rfl⟩
  · exact .inr ⟨c, fun h => h₂.ne (by rw [h]), rfl⟩
  · rcases h₂.symm.1 with ⟨e, -, h⟩ | h
    · simp at h
    · simp [mem_triangleSet_xx_left] at h
  · rcases h₁.1 with ⟨e, -, h⟩ | h
    · simp at h
    · simp [mem_triangleSet_yy_left] at h

/-- If `E'' = B ∪ A'`, `B ⊆ E_{xy}`, `A' ⊆ A` is a solution for `G(H)`, then `E' = N ∪ A'` is a
normal solution for `G(H)` and `|N| ≤ |B|`.

The paper states `|N| ≤ |B|` without a reason. The vertex `x_{ij}` has degree 2, so a solution
contains both of its edges, or one of them together with `(x_i, x_j)`: at least two of the three
edges of the triangle `{x_i, x_j, x_{ij}}`. The triangles are edge-disjoint, and `N` has exactly two
edges of each. -/
theorem isSpanner_normalGraph_of_solution [Finite X] [Finite Y] {A A' : Set (X × Y)} (hA : A' ⊆ A)
    {B : Set (Sym2 (Vertex X Y))} (hB : B ⊆ triangleSet X Y)
    (h : IsSpanner (reductionGraph A) (SimpleGraph.fromEdgeSet (crossSet A' ∪ B)) 2) :
    IsSpanner (reductionGraph A) (normalGraph A') 2 ∧ (normalSet X Y).ncard ≤ B.ncard := by
  have hle := h.1
  rw [isSpanner_two_iff hle] at h
  constructor
  · -- the middle vertex `w` of an edge in `A \ A'` serves in `N ∪ A'` too
    rw [isSpanner_normalGraph_iff_cross hA]
    intro i a hia hia'
    have hcross : ∀ {k c}, (SimpleGraph.fromEdgeSet (crossSet A' ∪ B)).Adj (.x k) (.y c) →
        (k, c) ∈ A' := fun h' =>
      h'.1.elim mem_crossSet_xy.1 fun h' => absurd (hB h') not_mem_triangleSet_xy
    obtain ⟨w, h₁, h₂⟩ := h _ _ (reductionGraph_adj_xy.2 hia) fun h' => hia' (hcross h')
    rcases eq_of_adj_of_adj (hle h₁) (hle h₂) with ⟨k, hk, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨_, normalGraph_adj_xx hk.symm, normalGraph_adj_xy.2 (hcross h₂)⟩
    · exact ⟨_, normalGraph_adj_xy.2 (hcross h₁), normalGraph_adj_yy hc⟩
  · refine ncard_normalSet_le (finite_triangleSet.subset hB) fun p => ?_
    -- three vertices `u`, `v`, `w`, of which `w` has no neighbours but `u` and `v`
    have key : ∀ u v w : Vertex X Y, u ≠ v → u ≠ w → v ≠ w → (∀ x, s(x, w) ∉ crossSet A') →
        s(u, v) ∉ crossSet A' → (∀ x, s(x, w) ∈ triangleSet X Y ↔ x = u ∨ x = v) →
        2 ≤ (B ∩ {s(u, v), s(u, w), s(v, w)}).ncard := by
      intro u v w huv huw hvw hw huv' hw'
      have hBw : ∀ x, (SimpleGraph.fromEdgeSet (crossSet A' ∪ B)).Adj x w → s(x, w) ∈ B :=
        fun x hx => hx.1.resolve_left (hw x)
      have hBuv : (SimpleGraph.fromEdgeSet (crossSet A' ∪ B)).Adj u v → s(u, v) ∈ B :=
        fun hx => hx.1.resolve_left huv'
      have hfin : (B ∩ {s(u, v), s(u, w), s(v, w)}).Finite := (Set.toFinite _).inter_of_right B
      have two : ∀ e f, e ≠ f → e ∈ B ∩ {s(u, v), s(u, w), s(v, w)} →
          f ∈ B ∩ {s(u, v), s(u, w), s(v, w)} → 2 ≤ (B ∩ {s(u, v), s(u, w), s(v, w)}).ncard :=
        fun e f hef he hf => (Set.ncard_pair hef).symm.trans_le
          (Set.ncard_le_ncard (Set.insert_subset he (Set.singleton_subset_iff.2 hf)) hfin)
      have hmid : ∀ x y, (reductionGraph A).Adj x w →
          (∀ z, s(z, w) ∈ triangleSet X Y ↔ z = x ∨ z = y) → s(x, w) ∉ B →
            (SimpleGraph.fromEdgeSet (crossSet A' ∪ B)).Adj x y ∧ s(y, w) ∈ B := by
        intro x y hxw hxy hx
        obtain ⟨z, h₁, h₂⟩ := h x w hxw fun h' => hx (hBw x h')
        rcases (hxy z).1 (hB (hBw z h₂)) with rfl | rfl
        · exact absurd rfl h₁.ne
        · exact ⟨h₁, hBw z h₂⟩
      have hu : (reductionGraph A).Adj u w := ⟨.inr ((hw' u).2 (.inl rfl)), huw⟩
      have hv : (reductionGraph A).Adj v w := ⟨.inr ((hw' v).2 (.inr rfl)), hvw⟩
      by_cases hu' : s(u, w) ∈ B
      · by_cases hv' : s(v, w) ∈ B
        · exact two _ _ (by simp [huv, huw]) ⟨hu', by simp⟩ ⟨hv', by simp⟩
        · obtain ⟨h₁, -⟩ := hmid v u hv (fun z => (hw' z).trans or_comm) hv'
          exact two _ _ (by simp [hvw.symm, huw.symm]) ⟨hu', by simp⟩ ⟨hBuv h₁.symm, by simp⟩
      · obtain ⟨h₁, h₂⟩ := hmid u v hu hw' hu'
        exact two _ _ (by simp [huw.symm, hvw.symm]) ⟨h₂, by simp⟩ ⟨hBuv h₁, by simp⟩
    rcases p with ⟨⟨i, j⟩, hij⟩ | ⟨⟨i, j⟩, hij⟩
    · exact key _ _ _ (by simpa using hij.ne) (by simp) (by simp) (by simp [crossSet])
        (by simp [crossSet]) fun x => mem_triangleSet_xx_left
    · exact key _ _ _ (by simpa using hij.ne) (by simp) (by simp) (by simp [crossSet])
        (by simp [crossSet]) fun x => mem_triangleSet_yy_left

/-- `E' = N ∪ A'`, `A' ⊆ A`, is a normal solution for `G(H)` iff `A'` is an edge dominating set for
`H`. -/
theorem isSpanner_normalGraph_iff {A A' : Set (X × Y)} (hA : A' ⊆ A) :
    IsSpanner (reductionGraph A) (normalGraph A') 2 ↔ IsEdgeDominating A A' := by
  rw [isSpanner_normalGraph_iff_cross hA, IsEdgeDominating, and_iff_right hA]
  constructor
  · rintro h ⟨i, a⟩ ⟨hia, hia'⟩
    obtain ⟨w, h₁, h₂⟩ := h i a hia hia'
    rcases eq_of_adj_of_adj (normalGraph_le hA h₁) (normalGraph_le hA h₂) with
      ⟨k, -, rfl⟩ | ⟨c, -, rfl⟩
    · exact ⟨(k, a), normalGraph_adj_xy.1 h₂, .inr rfl⟩
    · exact ⟨(i, c), normalGraph_adj_xy.1 h₁, .inl rfl⟩
  · intro h i a hia hia'
    obtain ⟨⟨k, c⟩, hf, rfl | rfl⟩ := h (i, a) ⟨hia, hia'⟩
    · exact ⟨.y c, normalGraph_adj_xy.2 hf,
        normalGraph_adj_yy fun e => hia' (by simpa [← e] using hf)⟩
    · exact ⟨.x k, normalGraph_adj_xx fun e => hia' (by simpa [e] using hf),
        normalGraph_adj_xy.2 hf⟩

/-- The reduction: `H` has an edge dominating set of size at most `K` iff `G(H)` has a 2-spanner
with at most `m = K + n_x (n_x - 1) + n_y (n_y - 1)` edges. -/
theorem exists_isSpanner_reductionGraph_iff [Finite X] [Finite Y] (A : Set (X × Y)) (K : ℕ) :
    (∃ G', IsSpanner (reductionGraph A) G' 2 ∧ G'.edgeSet.ncard ≤
      K + Nat.card X * (Nat.card X - 1) + Nat.card Y * (Nat.card Y - 1)) ↔
    ∃ A', IsEdgeDominating A A' ∧ A'.ncard ≤ K := by
  constructor
  · rintro ⟨G', hG', hcard⟩
    -- the parts `A'` and `B` of the edge set of the spanner
    let A' : Set (X × Y) := {e | s(Vertex.x e.1, Vertex.y e.2) ∈ G'.edgeSet}
    let B : Set (Sym2 (Vertex X Y)) := G'.edgeSet ∩ triangleSet X Y
    have hA : A' ⊆ A := fun e he => reductionGraph_adj_xy.1 (hG'.1 he)
    have hE : G'.edgeSet = crossSet A' ∪ B := by
      ext e
      constructor
      · intro he
        rcases (show e ∈ crossSet A ∪ triangleSet X Y from
          (SimpleGraph.edgeSet_fromEdgeSet (crossSet A ∪ triangleSet X Y) ▸
            SimpleGraph.edgeSet_mono hG'.1 he :).1) with ⟨f, -, rfl⟩ | h
        · exact .inl ⟨f, he, rfl⟩
        · exact .inr ⟨he, h⟩
      · rintro (⟨f, hf, rfl⟩ | h)
        exacts [hf, h.1]
    have hB : B ⊆ triangleSet X Y := Set.inter_subset_right
    have hG : G' = SimpleGraph.fromEdgeSet (crossSet A' ∪ B) := by
      rw [← hE, SimpleGraph.fromEdgeSet_edgeSet]
    obtain ⟨h₁, h₂⟩ := isSpanner_normalGraph_of_solution hA hB (hG ▸ hG')
    refine ⟨A', (isSpanner_normalGraph_iff hA).1 h₁, ?_⟩
    rw [hE, Set.ncard_union_eq ((disjoint_crossSet_triangleSet A').mono_right hB)
      (finite_crossSet A') (finite_triangleSet.subset hB), ncard_crossSet] at hcard
    rw [ncard_normalSet] at h₂
    omega
  · rintro ⟨A', hA', hcard⟩
    refine ⟨normalGraph A', (isSpanner_normalGraph_iff hA'.1).2 hA', ?_⟩
    rw [ncard_edgeSet_normalGraph]
    omega

/-- `G(H)` is connected when `H` has an edge. -/
theorem connected_reductionGraph {A : Set (X × Y)} (hA : A.Nonempty) :
    (reductionGraph A).Connected := by
  obtain ⟨⟨i, a⟩, hia⟩ := hA
  have hx : ∀ k, (reductionGraph A).Reachable (.x i) (.x k) := fun k => by
    rcases eq_or_ne i k with rfl | h
    · exact .rfl
    · exact (normalGraph_le le_rfl (normalGraph_adj_xx h)).reachable
  have hy : ∀ c, (reductionGraph A).Reachable (.x i) (.y c) := fun c => by
    have h₀ := (reductionGraph_adj_xy.2 hia).reachable
    rcases eq_or_ne a c with rfl | h
    · exact h₀
    · exact h₀.trans (normalGraph_le le_rfl (normalGraph_adj_yy h)).reachable
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨.x i, ?_⟩
  rintro (k | c | ⟨k, l, h⟩ | ⟨k, l, h⟩)
  · exact hx k
  · exact hy c
  · exact (hx k).trans (normalGraph_le le_rfl (normalGraph_adj_xx_left h)).reachable
  · exact (hy k).trans (normalGraph_le le_rfl (normalGraph_adj_yy_left h)).reachable

end Reduction

/-! ### Figures 1, 2 and 3 -/

/-- The graph `H` of Figure 1: the edges `x_1 y_1`, `x_1 y_2`, `x_2 y_1`, `x_3 y_2`, with the
indices from 0. -/
def figure1 : Set (Fin 3 × Fin 2) := {(0, 0), (0, 1), (1, 0), (2, 1)}

/-- The edges `A'` of `H` in the normal 2-spanner of Figure 3: `x_2 y_1` and `x_3 y_2`. -/
def figure3 : Set (Fin 3 × Fin 2) := {(1, 0), (2, 1)}

/-- **Figure 2** (`fig:2`). For the graph of Figure 1, `E_{xy}` has 12 edges, 8 of them in `N`. -/
theorem figure2_ncard : (triangleSet (Fin 3) (Fin 2)).ncard = 12 ∧
    (normalSet (Fin 3) (Fin 2)).ncard = 8 := by
  have h₁ : (normalSet (Fin 3) (Fin 2)).ncard = 8 := by simp [ncard_normalSet]
  have h₂ := two_mul_ncard_triangleSet (X := Fin 3) (Y := Fin 2)
  exact ⟨by omega, h₁⟩

/-- **Figure 3** (`fig:3`). `A'` is an edge dominating set of the graph of Figure 1, and `N ∪ A'` is
a normal 2-spanner, with 10 edges. -/
theorem figure3_isSpanner : IsEdgeDominating figure1 figure3 ∧
    IsSpanner (reductionGraph figure1) (normalGraph figure3) 2 ∧
      (normalGraph figure3).edgeSet.ncard = 10 := by
  have hsub : figure3 ⊆ figure1 := by simp [figure1, figure3, Set.insert_subset_iff]
  have h : IsEdgeDominating figure1 figure3 := by
    refine ⟨hsub, ?_⟩
    rintro e ⟨he, -⟩
    simp only [figure1, Set.mem_insert_iff, Set.mem_singleton_iff] at he
    simp only [figure3, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left]
    rcases he with rfl | rfl | rfl | rfl <;> decide
  refine ⟨h, (isSpanner_normalGraph_iff hsub).2 h, ?_⟩
  rw [ncard_edgeSet_normalGraph, figure3, Set.ncard_pair (by decide)]
  simp

end Peleg1989
