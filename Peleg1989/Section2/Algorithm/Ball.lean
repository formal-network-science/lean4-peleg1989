module

public import Mathlib.Basic.Real.Basic
public import Peleg1989.Section2.Algorithm.BallGrowing

/-! # The balls of the algorithm

The growth from a vertex `c` stops at a ball `B_j` (`Peleg1989.BallGrowing.exists_grow_eq_ball`).
When the test is `|B_{j+1}| ≤ k |B_j|` for a real number `k ≥ 1`, then `k ^ j ≤ |B_j|`
(`Peleg1989.BallGrowing.pow_le_length_ball`), so that the radius `j` is at most `log_k n`, and at
most `(k - 1) |B_j|` remaining vertices outside `B_j` have a neighbor in `B_j`. Every vertex of
`B_j` is joined to `c` by a path of at most `j` edges of the tree
(`Peleg1989.BallGrowing.exists_walk_ball`). -/

@[expose] public section

namespace Peleg1989.BallGrowing

variable {E : List (ℕ × ℕ)} {R : List ℕ} {B : List (ℕ × ℕ)} {c j u v : ℕ}
  {stop : ℕ → ℕ → Bool}

/-- The adjacency test holds for two distinct vertices whose pair is in the list, in either
order. -/
theorem adj_iff : adj E u v = true ↔ u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) := by
  simp [adj]

/-- The adjacency test is symmetric. -/
theorem adj_comm (E : List (ℕ × ℕ)) (u v : ℕ) : adj E u v = adj E v u := by
  rw [Bool.eq_iff_iff, adj_iff, adj_iff, ne_comm, or_comm]

/-! ### One step -/

/-- A ball has as many vertices as pairs. -/
@[simp]
theorem length_verts (B : List (ℕ × ℕ)) : (verts B).length = B.length := List.length_map _

/-- The vertices of a ball are the first components of its pairs. -/
theorem mem_verts : v ∈ verts B ↔ ∃ p, (v, p) ∈ B := by
  simp [verts]

/-- The boundary of `B` consists of the vertices of `R` outside `B` with a neighbor in `B`. -/
theorem mem_boundary : v ∈ boundary E R B ↔ v ∈ R ∧ v ∉ verts B ∧ ∃ u ∈ verts B, adj E v u := by
  simp [boundary, mem_verts]

/-- The vertices of the next ball are those of the ball and of its boundary. -/
theorem verts_nextBall : verts (nextBall E R B) = verts B ++ boundary E R B := by
  simp [verts, nextBall, Function.comp_def]

/-- The size of the next ball is that of the ball and of its boundary. -/
theorem length_nextBall : (nextBall E R B).length = B.length + (boundary E R B).length := by
  simp [nextBall]

/-- The next ball contains the ball. -/
theorem subset_nextBall : B ⊆ nextBall E R B := List.subset_append_left _ _

/-- The parent of a vertex with a neighbor in the ball `B` is such a neighbor. -/
theorem parent_spec (h : ∃ u ∈ verts B, adj E v u) :
    parent E B v ∈ verts B ∧ adj E v (parent E B v) := by
  obtain ⟨u, hu, huv⟩ := h
  obtain ⟨p, hp⟩ := mem_verts.1 hu
  have hsome : (B.find? fun q => adj E v q.1).isSome := List.find?_isSome.2 ⟨_, hp, huv⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hsome
  rw [parent, hq, Option.getD_some]
  exact ⟨mem_verts.2 ⟨q.2, List.mem_of_find?_eq_some hq⟩,
    List.find?_some (p := fun q : ℕ × ℕ => adj E v q.1) hq⟩

/-! ### The balls `B_j` -/

/-- The ball `B_j` around `c` in the graph of the vertices of `R`. -/
def ball (E : List (ℕ × ℕ)) (R : List ℕ) (c j : ℕ) : List (ℕ × ℕ) := (nextBall E R)^[j] [(c, c)]

/-- The ball `B_0` consists of the center. -/
@[simp]
theorem ball_zero : ball E R c 0 = [(c, c)] := rfl

/-- The ball `B_{j+1}` is the next ball after `B_j`. -/
theorem ball_succ : ball E R c (j + 1) = nextBall E R (ball E R c j) :=
  Function.iterate_succ_apply' _ _ _

/-- Every ball contains its center. -/
theorem center_mem_ball : c ∈ verts (ball E R c j) := by
  induction j with
  | zero => simp [verts]
  | succ j ih =>
    rw [ball_succ, verts_nextBall]
    exact List.mem_append_left _ ih

/-- The vertices of the balls are in `R`. -/
theorem verts_ball_subset (hc : c ∈ R) : verts (ball E R c j) ⊆ R := by
  induction j with
  | zero => simpa [verts] using hc
  | succ j ih =>
    rw [ball_succ, verts_nextBall]
    exact List.append_subset.2 ⟨ih, fun _ hv => (mem_boundary.1 hv).1⟩

/-- No vertex is repeated in a ball. -/
theorem nodup_verts_ball (hR : R.Nodup) : (verts (ball E R c j)).Nodup := by
  induction j with
  | zero => simp [verts]
  | succ j ih =>
    rw [ball_succ, verts_nextBall]
    exact ih.append (hR.filter _) fun v hv hv' => (mem_boundary.1 hv').2.1 hv

/-- A ball has at most as many vertices as `R`. -/
theorem length_ball_le (hR : R.Nodup) (hc : c ∈ R) : (ball E R c j).length ≤ R.length := by
  rw [← length_verts]
  exact ((nodup_verts_ball hR).subperm (verts_ball_subset hc)).length_le

/-- Each pair of a ball is the loop of the center, or an edge between two vertices of the ball. -/
theorem eq_or_adj_of_mem_ball (h : (u, v) ∈ ball E R c j) :
    (u = c ∧ v = c) ∨ (adj E u v ∧ v ∈ verts (ball E R c j)) := by
  induction j with
  | zero => exact Or.inl (by simpa using h)
  | succ j ih =>
    rw [ball_succ, nextBall, List.mem_append, List.mem_map] at h
    rw [ball_succ, verts_nextBall]
    obtain h | ⟨w, hw, hwe⟩ := h
    · exact (ih h).imp_right fun h => ⟨h.1, List.mem_append_left _ h.2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hwe
      have := parent_spec (mem_boundary.1 hw).2.2
      exact Or.inr ⟨this.2, List.mem_append_left _ this.1⟩

/-- Every vertex of the ball `B_j` is joined to the center by a walk of at most `j` edges that go
from vertices to their parents. The walk is in any graph `H` whose vertices have names in `ℕ`, such
that the vertices of the ball are names and the pairs of the ball are edges of `H`. -/
theorem exists_walk_ball {W : Type*} {H : SimpleGraph W} {f : W → ℕ} (hf : Function.Injective f)
    (hverts : ∀ v ∈ verts (ball E R c j), ∃ a, f a = v)
    (hadj : ∀ a b, (f a, f b) ∈ ball E R c j → f a ≠ f b → H.Adj a b) {a z : W} (hz : f z = c)
    (ha : f a ∈ verts (ball E R c j)) : ∃ p : H.Walk a z, p.length ≤ j := by
  induction j generalizing a with
  | zero =>
    have : f a = c := by simpa [verts] using ha
    obtain rfl := hf (this.trans hz.symm)
    exact ⟨.nil, le_rfl⟩
  | succ j ih =>
    rw [ball_succ] at hverts hadj ha
    have hsub : ∀ {v}, v ∈ verts (ball E R c j) → v ∈ verts (nextBall E R (ball E R c j)) :=
      fun h => by
        rw [verts_nextBall]
        exact List.mem_append_left _ h
    replace ih := @ih (fun v hv => hverts v (hsub hv))
      fun a b h => hadj a b (subset_nextBall h)
    rw [verts_nextBall, List.mem_append] at ha
    obtain ha | ha := ha
    · obtain ⟨p, hp⟩ := ih ha
      exact ⟨p, hp.trans (Nat.le_succ _)⟩
    · obtain ⟨hpar, hpadj⟩ := parent_spec (mem_boundary.1 ha).2.2
      obtain ⟨b, hb⟩ := hverts _ (hsub hpar)
      rw [← hb] at hpar hpadj
      obtain ⟨p, hp⟩ := ih hpar
      refine ⟨.cons (hadj a b ?_ (adj_iff.1 hpadj).1) p, by simpa using hp⟩
      rw [hb]
      exact List.mem_append_right _ (List.mem_map_of_mem ha)

/-! ### The ball at which the growth stops -/

/-- When the test does not hold before `B_j`, each ball up to `B_j` has a vertex more than the one
before, so that `B_j` has more than `j` vertices. -/
theorem lt_length_ball (hstop : ∀ m, stop m m = true)
    (hj : ∀ i < j, stop (ball E R c (i + 1)).length (ball E R c i).length = false) :
    j < (ball E R c j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ := ih fun i hi => hj i (hi.trans (Nat.lt_succ_self j))
    have h₂ := hj j (Nat.lt_succ_self j)
    have h₃ : (ball E R c j).length ≤ (ball E R c (j + 1)).length := by
      rw [ball_succ, length_nextBall]
      exact Nat.le_add_right _ _
    have h₄ : (ball E R c j).length ≠ (ball E R c (j + 1)).length := fun h => by
      rw [← h, hstop] at h₂
      simp at h₂
    omega

/-- The growth stops at the first ball `B_j` for which the test holds, provided that the test holds
for two balls of the same size. -/
theorem exists_grow_eq_ball (hR : R.Nodup) (hc : c ∈ R) (hstop : ∀ m, stop m m = true) :
    ∃ j, grow E R stop c = ball E R c j ∧
      stop (ball E R c (j + 1)).length (ball E R c j).length = true ∧
      ∀ i < j, stop (ball E R c (i + 1)).length (ball E R c i).length = false := by
  have key : ∀ i, ∃ j ≤ i, (growStep E R stop)^[i] [(c, c)] = ball E R c j ∧
      (∀ i < j, stop (ball E R c (i + 1)).length (ball E R c i).length = false) ∧
      (j = i ∨ stop (ball E R c (j + 1)).length (ball E R c j).length = true) := by
    intro i
    induction i with
    | zero => exact ⟨0, le_rfl, rfl, by simp, Or.inl rfl⟩
    | succ i ih =>
      obtain ⟨j, hj, h₁, h₂, h₃⟩ := ih
      rw [Function.iterate_succ_apply', h₁]
      by_cases hs : stop (ball E R c (j + 1)).length (ball E R c j).length = true
      · refine ⟨j, hj.trans (Nat.le_succ _), ?_, h₂, Or.inr hs⟩
        rw [growStep, ← ball_succ, ite_eq_left hs]
      · obtain rfl := h₃.resolve_right hs
        refine ⟨j + 1, le_rfl, ?_, fun i hi => ?_, Or.inl rfl⟩
        · rw [growStep, ← ball_succ, ite_eq_right hs]
        · obtain hi | rfl := (Nat.lt_succ_iff.1 hi).lt_or_eq
          · exact h₂ i hi
          · simpa using hs
  obtain ⟨j, -, h₁, h₂, h₃⟩ := key R.length
  refine ⟨j, h₁, ?_, h₂⟩
  obtain rfl | h₃ := h₃
  · by_contra hs
    have := lt_length_ball (E := E) (R := R) (c := c) (j := R.length + 1) hstop fun i hi => by
      obtain hi | rfl := (Nat.lt_succ_iff.1 hi).lt_or_eq
      · exact h₂ i hi
      · simpa using hs
    have := length_ball_le (E := E) (j := R.length + 1) hR hc
    omega
  · exact h₃

/-- The test `stop` compares the ratio of two numbers with the real number `k`. -/
def IsRatioTest (stop : ℕ → ℕ → Bool) (k : ℝ) : Prop :=
  ∀ m' m : ℕ, stop m' m = true ↔ (m' : ℝ) ≤ k * m

/-- For `k ≥ 1` the test holds for two balls of the same size. -/
theorem IsRatioTest.self {k : ℝ} (h : IsRatioTest stop k) (hk : 1 ≤ k) (m : ℕ) :
    stop m m = true :=
  (h m m).2 (le_mul_of_one_le_left (Nat.cast_nonneg m) hk)

/-- When the ratio of the sizes of consecutive balls is more than `k` up to `B_j`, the ball `B_j`
has at least `k ^ j` vertices. -/
theorem pow_le_length_ball {k : ℝ} (h : IsRatioTest stop k) (hk : 0 ≤ k)
    (hj : ∀ i < j, stop (ball E R c (i + 1)).length (ball E R c i).length = false) :
    k ^ j ≤ (ball E R c j).length := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ : ¬ ((ball E R c (j + 1)).length : ℝ) ≤ k * (ball E R c j).length := by
      rw [← h, hj j (Nat.lt_succ_self j)]
      simp
    calc k ^ (j + 1) = k * k ^ j := pow_succ' _ _
      _ ≤ k * (ball E R c j).length :=
        mul_le_mul_of_nonneg_left (ih fun i hi => hj i (hi.trans (Nat.lt_succ_self j))) hk
      _ ≤ _ := (not_le.1 h₁).le

end Peleg1989.BallGrowing
