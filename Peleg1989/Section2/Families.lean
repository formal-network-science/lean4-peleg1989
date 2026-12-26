module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Peleg1989.External.PelegUllman1987.Hypercube
public import Peleg1989.Section2.LowerBound
import Peleg1989.Basic.Combinatorics.ShortestPathTree

/-! # Section 2: families of graphs with optimal spanners

The claims made in the running text between Theorem 2.9 and Lemma 2.10, with Lemma 2.10. Planar
graphs are in `Peleg1989.Section2.Planar`. -/

@[expose] public section

namespace Peleg1989

/-- A family of graphs: a set of graphs, each on the vertices `0, …, n - 1` for some `n`. -/
abbrev Family : Type := Set (Σ n : ℕ, SimpleGraph (Fin n))

/-- A family `𝒢` of graphs is said to have an optimal spanner if for every `n`-vertex graph
`G ∈ 𝒢` there is an `O(1)`-spanner with `O(n)` edges. -/
def HasOptimalSpanner (F : Family) : Prop :=
  ∃ t C : ℝ, ∀ G ∈ F, ∃ G', IsSpanner G.2 G' t ∧ (G'.edgeSet.ncard : ℝ) ≤ C * G.1

/-- The graphs with `O(|V|)` edges, with the constant `C`. -/
def linearFamily (C : ℝ) : Family := {G | (G.2.edgeSet.ncard : ℝ) ≤ C * G.1}

/-- **Section 2, sparse classes** (`text:2-sparse`). Every class of graphs with `O(|V|)` edges has
an optimal spanner, as in such a class each graph `G` can be taken as its own 1-spanner. -/
theorem hasOptimalSpanner_of_linear {F : Family} {C : ℝ} (hF : F ⊆ linearFamily C) :
    (∀ G ∈ F, IsSpanner G.2 G.2 1) ∧ HasOptimalSpanner F := by
  have h : ∀ G ∈ F, IsSpanner G.2 G.2 1 := fun G _ => isSpanner_self G.2 le_rfl
  exact ⟨h, 1, C, fun G hG => ⟨G.2, h G hG, hF hG⟩⟩

/-- **Section 2, bounded degree** (`text:2-degree`). The graphs whose degrees are at most `Δ` have
at most `(Δ / 2) |V|` edges. -/
theorem boundedDegree_subset (Δ : ℕ) :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | ∀ v, (G.2.neighborSet v).ncard ≤ Δ} ⊆
      linearFamily (Δ / 2) := by
  rintro ⟨n, G⟩ hG
  have h := SimpleGraph.two_mul_ncard_edgeSet_le_of_ncard_neighborSet_le hG
  rw [Fintype.card_fin] at h
  have h' : 2 * (G.edgeSet.ncard : ℝ) ≤ Δ * n := by exact_mod_cast h
  change (G.edgeSet.ncard : ℝ) ≤ Δ / 2 * n
  linarith

/-- The family of the graphs isomorphic to one of the graphs `H i`. -/
def familyOf {ι : Type*} {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) : Family :=
  {G | ∃ i, Nonempty (G.2 ≃g H i)}

/-- The butterfly of dimension `d`: its vertices are the pairs of a level `0, …, d` and a binary
word of length `d`, and the vertex `(i, w)` is joined to `(i + 1, w)` and to `(i + 1, w')`, where
`w'` differs from `w` in the position `i` only. -/
def butterfly (d : ℕ) : SimpleGraph (Fin (d + 1) × (Fin d → Bool)) :=
  SimpleGraph.fromRel fun a b => ∃ i : Fin d, a.1 = i.castSucc ∧ b.1 = i.succ ∧
    (b.2 = a.2 ∨ b.2 = Function.update a.2 i (!a.2 i))

/-- The cube-connected cycles of dimension `d`: each vertex `w` of the `d`-dimensional cube is
replaced by a cycle of vertices `(i, w)`, and `(i, w)` is joined to `(i, w')`, where `w'` differs
from `w` in the position `i` only. -/
def cubeConnectedCycles (d : ℕ) : SimpleGraph (Fin d × (Fin d → Bool)) :=
  SimpleGraph.fromRel fun a b => ((SimpleGraph.cycleGraph d).Adj a.1 b.1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 ∧ b.2 = Function.update a.2 a.1 (!a.2 a.1))

private theorem ncard_pair_le_two {α : Type*} (a b : α) : ({a, b} : Set α).ncard ≤ 2 :=
  (Set.ncard_insert_le a {b}).trans_eq (by rw [Set.ncard_singleton])

/-- Graphs isomorphic to graphs with degrees at most `Δ` have at most `(Δ / 2) |V|` edges. -/
private theorem familyOf_subset_linearFamily {ι : Type*} {W : ι → Type*}
    {H : ∀ i, SimpleGraph (W i)} {Δ : ℕ} (h : ∀ i v, ((H i).neighborSet v).ncard ≤ Δ) :
    familyOf H ⊆ linearFamily (Δ / 2) := by
  rintro ⟨n, G⟩ ⟨i, ⟨e⟩⟩
  refine boundedDegree_subset Δ fun v => ?_
  rw [← Nat.card_coe_set_eq, Nat.card_congr (e.mapNeighborSet v), Nat.card_coe_set_eq]
  exact h i (e v)

private theorem ncard_neighborSet_cycleGraph_le (n : ℕ) (v : Fin n) :
    ((SimpleGraph.cycleGraph n).neighborSet v).ncard ≤ 2 := by
  match n with
  | 0 => exact v.elim0
  | 1 => simp [SimpleGraph.cycleGraph_one_eq_bot]
  | n + 2 =>
    rw [SimpleGraph.cycleGraph_neighborSet]
    exact ncard_pair_le_two _ _

private theorem ncard_neighborSet_pathGraph_le {n : ℕ} (v : Fin n) :
    ((SimpleGraph.pathGraph n).neighborSet v).ncard ≤ 2 :=
  (Set.ncard_le_ncard (fun _ h => SimpleGraph.pathGraph_le_cycleGraph h) (Set.toFinite _)).trans
    (ncard_neighborSet_cycleGraph_le n v)

/-- A vertex of the butterfly has at most two neighbors on the next level and at most two on the
level before. -/
private theorem ncard_neighborSet_butterfly_le (d : ℕ) (a : Fin (d + 1) × (Fin d → Bool)) :
    ((butterfly d).neighborSet a).ncard ≤ 4 := by
  let A : Set (Fin (d + 1) × (Fin d → Bool)) := {b | ∃ i : Fin d, a.1 = i.castSucc ∧ b.1 = i.succ ∧
    (b.2 = a.2 ∨ b.2 = Function.update a.2 i (!a.2 i))}
  let B : Set (Fin (d + 1) × (Fin d → Bool)) := {b | ∃ i : Fin d, b.1 = i.castSucc ∧ a.1 = i.succ ∧
    (a.2 = b.2 ∨ a.2 = Function.update b.2 i (!b.2 i))}
  have hsub : (butterfly d).neighborSet a ⊆ A ∪ B := fun b h => h.2
  have hA : A.ncard ≤ 2 := by
    by_cases h : ∃ i : Fin d, a.1 = i.castSucc
    · obtain ⟨i, hi⟩ := h
      refine (Set.ncard_le_ncard (t := {(i.succ, a.2), (i.succ, Function.update a.2 i (!a.2 i))}) ?_
        (Set.toFinite _)).trans (ncard_pair_le_two _ _)
      rintro ⟨l, w⟩ ⟨j, hj, hl, hw⟩
      obtain rfl : i = j := Fin.castSucc_injective d (hi.symm.trans hj)
      simp only at hl hw
      subst hl
      exact hw.imp (fun h => by rw [h]) fun h => by rw [h]; rfl
    · have : A = ∅ := Set.eq_empty_of_forall_notMem fun b ⟨i, hi, _⟩ => h ⟨i, hi⟩
      simp [this]
  have hB : B.ncard ≤ 2 := by
    by_cases h : ∃ i : Fin d, a.1 = i.succ
    · obtain ⟨i, hi⟩ := h
      refine (Set.ncard_le_ncard
        (t := {(i.castSucc, a.2), (i.castSucc, Function.update a.2 i (!a.2 i))}) ?_
        (Set.toFinite _)).trans (ncard_pair_le_two _ _)
      rintro ⟨l, w⟩ ⟨j, hl, hj, hw⟩
      obtain rfl : i = j := Fin.succ_injective d (hi.symm.trans hj)
      simp only at hl hw
      subst hl
      refine hw.imp (fun h => by rw [h]) fun h => ?_
      rw [h]
      simp
    · have : B = ∅ := Set.eq_empty_of_forall_notMem fun b ⟨i, _, hi, _⟩ => h ⟨i, hi⟩
      simp [this]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  have := Set.ncard_union_le A B
  omega

/-- A vertex of the cube-connected cycles has at most two neighbors on its cycle and one neighbor on
another cycle. -/
private theorem ncard_neighborSet_cubeConnectedCycles_le (d : ℕ) (a : Fin d × (Fin d → Bool)) :
    ((cubeConnectedCycles d).neighborSet a).ncard ≤ 3 := by
  have hsub : (cubeConnectedCycles d).neighborSet a ⊆
      (SimpleGraph.cycleGraph d).neighborSet a.1 ×ˢ {a.2} ∪
        {(a.1, Function.update a.2 a.1 (!a.2 a.1))} := by
    rintro ⟨i, w⟩ ⟨-, (⟨h, h'⟩ | ⟨h, h'⟩) | (⟨h, h'⟩ | ⟨h, h'⟩)⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Prod.ext h h')
    · exact Or.inl ⟨h.symm, h'.symm⟩
    · refine Or.inr (Prod.ext h.symm ?_)
      simp only at h h' ⊢
      rw [h', h]
      simp
  have h₁ := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h₂ := Set.ncard_union_le ((SimpleGraph.cycleGraph d).neighborSet a.1 ×ˢ {a.2})
    {(a.1, Function.update a.2 a.1 (!a.2 a.1))}
  have h₃ := ncard_neighborSet_cycleGraph_le d a.1
  rw [Set.ncard_prod, Set.ncard_singleton, Set.ncard_singleton] at h₂
  omega

/-- **Section 2, communication networks** (`text:2-networks`). The rings, the meshes, the trees, the
butterflies and the cube-connected cycles are classes of graphs with `O(|V|)` edges. -/
theorem networks_subset :
    familyOf SimpleGraph.cycleGraph ⊆ linearFamily 1 ∧
    familyOf (fun p : ℕ × ℕ => SimpleGraph.pathGraph p.1 □ SimpleGraph.pathGraph p.2) ⊆
      linearFamily 2 ∧
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsTree} ⊆ linearFamily 1 ∧
    familyOf butterfly ⊆ linearFamily 2 ∧
    familyOf cubeConnectedCycles ⊆ linearFamily (3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using familyOf_subset_linearFamily (Δ := 2) ncard_neighborSet_cycleGraph_le
  · have h : ∀ (p : ℕ × ℕ) v, ((SimpleGraph.pathGraph p.1 □ SimpleGraph.pathGraph p.2).neighborSet
        v).ncard ≤ 4 := by
      rintro ⟨m, n⟩ ⟨x, y⟩
      rw [SimpleGraph.neighborSet_boxProd]
      refine (Set.ncard_union_le _ _).trans ?_
      rw [Set.ncard_prod, Set.ncard_prod, Set.ncard_singleton, Set.ncard_singleton, mul_one,
        one_mul]
      exact Nat.add_le_add (ncard_neighborSet_pathGraph_le x) (ncard_neighborSet_pathGraph_le y)
    have := familyOf_subset_linearFamily (Δ := 4) h
    norm_num at this
    exact this
  · rintro ⟨n, T⟩ hT
    have h := (show T.IsTree from hT).ncard_edgeSet_add_one
    rw [Nat.card_fin] at h
    change (T.edgeSet.ncard : ℝ) ≤ 1 * n
    rw [one_mul]
    exact_mod_cast (by omega : T.edgeSet.ncard ≤ n)
  · have := familyOf_subset_linearFamily (Δ := 4) ncard_neighborSet_butterfly_le
    norm_num at this
    exact this
  · simpa using familyOf_subset_linearFamily (Δ := 3) ncard_neighborSet_cubeConnectedCycles_le

/-- `T` is a shortest-paths tree of `G` rooted at `r`. -/
def IsShortestPathsTree {V : Type*} (G T : SimpleGraph V) (r : V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist r v = G.dist r v

/-- **Section 2, bounded diameter** (`text:2-diameter`). For the graphs of diameter at most `D`, any
rooted shortest-paths tree is an optimal spanner: each vertex is the root of one, and each of them
is a `2D`-spanner with `n - 1` edges. -/
theorem boundedDiameter {n D : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hD : ∀ u v, G.dist u v ≤ D) (r : Fin n) :
    (∃ T, IsShortestPathsTree G T r) ∧
      ∀ T, IsShortestPathsTree G T r → IsSpanner G T (2 * D) ∧ T.edgeSet.ncard = n - 1 := by
  refine ⟨?_, fun T ⟨hTG, hT, hdist⟩ => ⟨?_, ?_⟩⟩
  · obtain ⟨T, hTG, hT, hdist⟩ := hG.exists_isTree_le_dist_eq r
    exact ⟨T, hTG, hT, hdist⟩
  · rw [lemma2_1 hTG]
    intro u v _
    refine ⟨hT.connected u v, ?_⟩
    have h₁ : T.dist u v ≤ T.dist u r + T.dist r v := hT.connected.dist_triangle
    rw [T.dist_comm (u := u) (v := r), hdist, hdist] at h₁
    exact_mod_cast (by linarith [hD r u, hD r v] : T.dist u v ≤ 2 * D)
  · have h := hT.ncard_edgeSet_add_one
    rw [Nat.card_fin] at h
    omega

/-- The connected graphs of diameter at most `D` have an optimal spanner. -/
theorem hasOptimalSpanner_boundedDiameter (D : ℕ) :
    HasOptimalSpanner {G | G.2.Connected ∧ ∀ u v, G.2.dist u v ≤ D} := by
  refine ⟨2 * D, 1, ?_⟩
  rintro ⟨n, G⟩ ⟨hG, hD⟩
  obtain ⟨r⟩ := hG.nonempty
  obtain ⟨⟨T, hT⟩, h⟩ := boundedDiameter hG hD r
  obtain ⟨hS, hcard⟩ := h T hT
  refine ⟨T, hS, ?_⟩
  change (T.edgeSet.ncard : ℝ) ≤ 1 * n
  rw [one_mul]
  exact_mod_cast hcard.trans_le (Nat.sub_le n 1)

/-! ### Hypercubes -/

/-- **Section 2, the girth of the cube** (`text:2-cube-girth`). The `d`-dimensional cube has girth
4, for `d ≥ 2`. -/
theorem egirth_cube {d : ℕ} (hd : 2 ≤ d) : (cube d).egirth = 4 := by
  refine le_antisymm ?_ (four_le_egirth_cube d)
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  let x : Fin d → Bool := fun _ => false
  let y := Function.update x i (!x i)
  let y' := Function.update x j (!x j)
  let z := Function.update y j (!y j)
  have hz : z = Function.update y' i (!y' i) := by
    simp only [z, y, y', Function.update_of_ne hij, Function.update_of_ne hij.symm]
    exact Function.update_comm hij _ _ _
  have h₁ : (cube d).Adj x y := cube_adj_flip x i
  have h₂ : (cube d).Adj y z := cube_adj_flip y j
  have h₃ : (cube d).Adj x y' := cube_adj_flip x j
  have h₄ : (cube d).Adj y' z := hz ▸ cube_adj_flip y' i
  have hxz : x ≠ z := fun h => by
    have := congrFun h j
    simp [z, y, x, hij.symm] at this
  have hyy' : y ≠ y' := fun h => by
    have := congrFun h i
    simp [y, y', x, hij] at this
  let p : (cube d).Walk x z := .cons h₁ (.cons h₂ .nil)
  let p' : (cube d).Walk x z := .cons h₃ (.cons h₄ .nil)
  have hp : p.IsPath := by simp [p, h₁.ne, h₂.ne, hxz]
  have hp' : p'.IsPath := by simp [p', h₃.ne, h₄.ne, hxz]
  have hne : p ≠ p' := fun h => hyy' (by
    have := congrArg SimpleGraph.Walk.support h
    simpa [p, p'] using this)
  obtain ⟨w, -, -, c, hc, hlen⟩ := hp.exists_isCycle_length_le_add_of_ne hp' hne
  exact hc.egirth_le_length.trans (by exact_mod_cast hlen)

/-- The `d`-dimensional cube has `d 2^{d - 1}` edges. -/
theorem ncard_edgeSet_cube (d : ℕ) : 2 * (cube d).edgeSet.ncard = d * 2 ^ d :=
  two_mul_ncard_edgeSet_cube d

/-- **Section 2, 2-spanners of the cube** (`text:2-cube-spanner`). By Lemma 2.8 the cube does not
have a sparse 2-spanner: its only 2-spanner is itself, which does not have `O(2^d)` edges. -/
theorem cube_two_spanner :
    (∀ d G', IsSpanner (cube d) G' 2 ↔ G' = cube d) ∧
      ¬ ∃ C : ℝ, ∀ d, ∃ G', IsSpanner (cube d) G' 2 ∧ (G'.edgeSet.ncard : ℝ) ≤ C * 2 ^ d := by
  have h : ∀ d G', IsSpanner (cube d) G' 2 ↔ G' = cube d := fun d G' =>
    lemma2_8 (r := 4) (by norm_num) (by norm_num)
      (by simpa using four_le_egirth_cube d) G'
  refine ⟨h, fun ⟨C, hC⟩ => ?_⟩
  obtain ⟨d, hd⟩ := exists_nat_gt (2 * C)
  obtain ⟨G', hG', hle⟩ := hC d
  rw [(h d G').1 hG'] at hle
  have h₁ : 2 * ((cube d).edgeSet.ncard : ℝ) = d * 2 ^ d := by
    exact_mod_cast ncard_edgeSet_cube d
  have h₂ : 2 * C * 2 ^ d < d * 2 ^ d := by gcongr
  linarith

/-- **Lemma 2.10** (`lem:2.10`). For every `d ≥ 0` the `d`-dimensional cube has a 3-spanner with
fewer than `7 · 2^d` edges. -/
theorem lemma2_10 (d : ℕ) : ∃ G', IsSpanner (cube d) G' 3 ∧ G'.edgeSet.ncard < 7 * 2 ^ d := by
  obtain ⟨G', hle, hwalk, hcard⟩ := External.PelegUllman1987.exists_spanner_cube d
  refine ⟨G', (isSpanner_iff_walk hle 3).2 fun x y hxy => ?_, hcard⟩
  obtain ⟨w, hw⟩ := hwalk x y hxy
  exact ⟨w, by exact_mod_cast hw⟩

/-- **Section 2, the hypercubes** (`text:2-cubes`). Optimal spanners do exist for the
hypercubes. -/
theorem hasOptimalSpanner_cube : HasOptimalSpanner (familyOf cube) := by
  refine ⟨3, 7, ?_⟩
  rintro ⟨n, G⟩ ⟨d, ⟨e⟩⟩
  obtain ⟨G', hG', hcard⟩ := lemma2_10 d
  refine ⟨_, hG'.of_iso e.symm, ?_⟩
  have hn : n = 2 ^ d := by simpa using Fintype.card_congr e.toEquiv
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
  change (G'.edgeSet.ncard : ℝ) ≤ 7 * n
  rw [hn]
  exact_mod_cast hcard.le

end Peleg1989
