module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Peleg1989.Basic.ClusterPartition

/-! # Awerbuch 1985: partitions into clusters of logarithmic radius

The partition is built by growing balls. While a set `W` of vertices remains, a ball around a vertex
`c ∈ W` grows in the graph induced by `W`, one layer at a time, for as long as each new layer
multiplies the size of the ball by more than `k`. The ball becomes a cluster with center `c` and
leaves `W`. -/

@[expose] public section

namespace External.Awerbuch1985

open Peleg1989

variable {V : Type*}

open scoped Classical in
/-- The ball of radius `j` around `c` in the graph that `W` induces in `G`: `c` alone for `j = 0`,
and then one more layer of neighbors in `W` at each step. -/
noncomputable def ball (G : SimpleGraph V) (W : Finset V) (c : V) : ℕ → Finset V
  | 0 => {c}
  | j + 1 => ball G W c j ∪ W.filter fun w => ∃ u ∈ ball G W c j, G.Adj u w

section Ball

variable (G : SimpleGraph V) {W : Finset V} {c : V}

/-- A ball lies in the ball of radius one more. -/
theorem ball_subset_succ (j : ℕ) : ball G W c j ⊆ ball G W c (j + 1) := by
  classical
  rw [ball]
  exact Finset.subset_union_left

/-- The center lies in each ball. -/
theorem center_mem_ball (j : ℕ) : c ∈ ball G W c j := by
  induction j with
  | zero => simp [ball]
  | succ j ih => exact ball_subset_succ G j ih

/-- The balls around a vertex of `W` are subsets of `W`. -/
theorem ball_subset (hc : c ∈ W) (j : ℕ) : ball G W c j ⊆ W := by
  classical
  induction j with
  | zero => simpa [ball] using hc
  | succ j ih =>
    rw [ball]
    exact Finset.union_subset ih (Finset.filter_subset _ _)

/-- A neighbor in `W` of the ball of radius `j` lies in the ball of radius `j + 1`. -/
theorem mem_ball_succ_of_adj {j : ℕ} {u w : V} (hu : u ∈ ball G W c j) (hw : w ∈ W)
    (h : G.Adj u w) : w ∈ ball G W c (j + 1) := by
  classical
  rw [ball]
  exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw, u, hu, h⟩)

/-- Every vertex of the ball of radius `j` is joined to the center by a walk of length at most `j`
inside the ball. -/
theorem exists_walk_ball (j : ℕ) (c' u : (ball G W c j : Set V)) (hc' : c'.1 = c) :
    ∃ p : (G.induce (ball G W c j : Set V)).Walk c' u, p.length ≤ j := by
  classical
  induction j with
  | zero =>
    obtain ⟨u, hu⟩ := u
    obtain ⟨c', h'⟩ := c'
    obtain rfl : c' = u := by
      rw [Finset.mem_coe, ball, Finset.mem_singleton] at hu
      exact hc'.trans hu.symm
    exact ⟨.nil, le_rfl⟩
  | succ j ih =>
    obtain ⟨u, hu⟩ := u
    have hsub : (ball G W c j : Set V) ≤ ball G W c (j + 1) :=
      Finset.coe_subset.2 (ball_subset_succ G j)
    have key : ∀ v (hv : v ∈ ball G W c j), ∃ p : (G.induce (ball G W c (j + 1) : Set V)).Walk c'
        ⟨v, hsub hv⟩, p.length ≤ j := by
      intro v hv
      obtain ⟨p, hp⟩ := ih ⟨c'.1, by rw [hc']; exact center_mem_ball G j⟩ ⟨v, hv⟩ hc'
      exact ⟨p.map (G.induceHomOfLE hsub).toHom, (SimpleGraph.Walk.length_map _ p).trans_le hp⟩
    have hu' := hu
    rw [Finset.mem_coe, ball, Finset.mem_union, Finset.mem_filter] at hu'
    rcases hu' with hu' | ⟨-, v, hv, hvu⟩
    · obtain ⟨p, hp⟩ := key u hu'
      exact ⟨p, by omega⟩
    · obtain ⟨p, hp⟩ := key v hv
      refine ⟨p.concat (SimpleGraph.comap_adj.2 hvu), ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      omega

/-- The growth stops: for `k > 1`, some ball is multiplied by at most `k` when its radius grows by
one, and the first such radius `j` satisfies `k ^ j ≤ |W|`. -/
theorem exists_radius {k : ℝ} (hk : 1 < k) (hc : c ∈ W) :
    ∃ j, ((ball G W c (j + 1)).card : ℝ) ≤ k * (ball G W c j).card ∧ k ^ j ≤ W.card := by
  have hcard : ∀ j, ((ball G W c j).card : ℝ) ≤ W.card := fun j => by
    exact_mod_cast Finset.card_le_card (ball_subset G hc j)
  have hgrow : ∀ j, (∀ i < j, k * (ball G W c i).card < (ball G W c (i + 1)).card) →
      k ^ j ≤ (ball G W c j).card := by
    intro j
    induction j with
    | zero => intro _; simp [ball]
    | succ j ih =>
      intro h
      calc k ^ (j + 1) = k * k ^ j := pow_succ' k j
        _ ≤ k * (ball G W c j).card :=
          mul_le_mul_of_nonneg_left (ih fun i hi => h i (by omega)) (by linarith)
        _ ≤ (ball G W c (j + 1)).card := (h j (by omega)).le
  have hex : ∃ j, ((ball G W c (j + 1)).card : ℝ) ≤ k * (ball G W c j).card := by
    by_contra! hne
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (W.card : ℝ) hk
    exact absurd ((hgrow j fun i _ => hne i).trans (hcard j)) (not_le.2 hj)
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, (hgrow _ fun i hi => ?_).trans (hcard _)⟩
  exact not_le.1 (Nat.find_min hex hi)

end Ball

/-- The partition of the graph induced by a set `W` of at most `N` vertices: pairwise disjoint
clusters that cover `W`, each with walks of length at most `log_k N` from its center to its vertices
inside the cluster, and with density at most `(k - 1) |W|`. By induction on `W`: the first cluster
is a ball `B` around a vertex of `W`, and a cluster of `W \ B` that neighbors `B` contains a vertex
of the next layer of the ball, which has at most `(k - 1) |B|` vertices. -/
theorem exists_partition_finset (G : SimpleGraph V) {k N : ℝ} (hk : 1 < k) (W : Finset V)
    (hW : (W.card : ℝ) ≤ N) :
    ∃ P : Finset (V × Finset V),
      (∀ p ∈ P, p.1 ∈ p.2 ∧ p.2 ⊆ W) ∧ (∀ v ∈ W, ∃ p ∈ P, v ∈ p.2) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.2 q.2) ∧
      (∀ p ∈ P, ∀ c u : (p.2 : Set V), c.1 = p.1 →
        ∃ w : (G.induce (p.2 : Set V)).Walk c u, (w.length : ℝ) ≤ Real.logb k N) ∧
      (density G P : ℝ) ≤ (k - 1) * W.card := by
  classical
  induction W using Finset.strongInduction with
  | H W ih =>
    rcases W.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨∅, by simp⟩
    obtain ⟨j, hj, hjW⟩ := exists_radius G hk hc
    set B := ball G W c j
    have hBW : B ⊆ W := ball_subset G hc j
    have hcB : c ∈ B := center_mem_ball G j
    have hcard : ((W \ B).card : ℝ) = W.card - B.card := by
      rw [Finset.card_sdiff_of_subset hBW, Nat.cast_sub (Finset.card_le_card hBW)]
    obtain ⟨P, hsub, hcov, hdisj, hwalk, hdens⟩ := ih (W \ B)
      ((Finset.sdiff_ssubset hBW ⟨c, hcB⟩)) (by
        have : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
        linarith)
    have hBP : ∀ q ∈ P, Disjoint B q.2 := fun q hq =>
      Finset.disjoint_of_subset_right (hsub q hq).2 Finset.disjoint_sdiff
    refine ⟨insert (c, B) P, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨hcB, hBW⟩
      · exact ⟨(hsub p hp).1, (hsub p hp).2.trans Finset.sdiff_subset⟩
    · intro v hv
      by_cases hvB : v ∈ B
      · exact ⟨_, Finset.mem_insert_self _ _, hvB⟩
      · obtain ⟨p, hp, hvp⟩ := hcov v (Finset.mem_sdiff.2 ⟨hv, hvB⟩)
        exact ⟨p, Finset.mem_insert_of_mem hp, hvp⟩
    · intro p hp q hq hpq
      rcases Finset.mem_insert.1 hp with rfl | hp <;> rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd rfl hpq
      · exact hBP q hq
      · exact (hBP p hp).symm
      · exact hdisj p hp q hq hpq
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · intro c' u hc'
        obtain ⟨w, hw⟩ := exists_walk_ball G j c' u hc'
        refine ⟨w, le_trans (Nat.cast_le.2 hw) ?_⟩
        have hkj : k ^ j ≤ N := hjW.trans hW
        rw [Real.le_logb_iff_rpow_le hk ((pow_pos (by linarith) j).trans_le hkj)]
        exact_mod_cast hkj
      · exact hwalk p hp
    · -- each neighbor of `B` among the later clusters contains a vertex of the next layer of `B`
      have hlayer : {q | q ∈ P ∧ ∃ u ∈ B, ∃ w ∈ q.2, G.Adj u w}.ncard ≤
          (ball G W c (j + 1) \ B).card := by
        have h : ∀ q : V × Finset V, ∃ w, (q ∈ P ∧ ∃ u ∈ B, ∃ w ∈ q.2, G.Adj u w) →
            w ∈ q.2 ∧ w ∈ ball G W c (j + 1) \ B := by
          intro q
          by_cases hq : q ∈ P ∧ ∃ u ∈ B, ∃ w ∈ q.2, G.Adj u w
          · obtain ⟨hqP, u, hu, w, hw, huw⟩ := hq
            have hwW := Finset.mem_sdiff.1 ((hsub q hqP).2 hw)
            exact ⟨w, fun _ => ⟨hw, Finset.mem_sdiff.2
              ⟨mem_ball_succ_of_adj G hu hwW.1 huw, hwW.2⟩⟩⟩
          · exact ⟨c, fun h => absurd h hq⟩
        choose f hf using h
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn f (fun q hq => (hf q hq).2) ?_ (Finset.finite_toSet _)
        intro q hq q' hq' hqq'
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj q hq.1 q' hq'.1 hne) (hf q hq).1
          (hqq' ▸ (hf q' hq').1)
      have h₁ : (density G (insert (c, B) P) : ℝ) ≤
          density G P + (ball G W c (j + 1) \ B).card := by
        exact_mod_cast (density_insert_le G (c, B) P).trans (Nat.add_le_add_left hlayer _)
      rw [Finset.card_sdiff_of_subset (ball_subset_succ G j),
        Nat.cast_sub (Finset.card_le_card (ball_subset_succ G j))] at h₁
      rw [hcard] at hdens
      linarith

/-- **Lemma 2.3** (`lem:2.3`), from Awerbuch (1985). Every `n`-vertex graph `G` has, for every
`1 < k < n`, a `(log_k n)`-partition `P` with density `ρ(P) ≤ (k - 1) n`.

Proof: ball growing. While a set `W` of vertices remains, let `B_j` be the ball of radius `j` around
a vertex `c ∈ W` in the graph induced by `W`, and take the least `j` with
`|B_{j + 1}| ≤ k |B_j|`. Then `k ^ j ≤ |B_j| ≤ n`, so `j ≤ log_k n`. The cluster is `B_j`, with the
center `c`, and it leaves `W`. Each pair of neighboring clusters is charged to the one that is
created first: the other one contains a vertex of `B_{j + 1} \ B_j`, so the cluster `B_j` is charged
at most `(k - 1) |B_j|` times, and the sum over the clusters is at most `(k - 1) n`. -/
theorem exists_partition {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℝ} (hk : 1 < k)
    (_hkn : k < Fintype.card V) :
    ∃ P, IsClusterPartition G (Real.logb k (Fintype.card V)) P ∧
      (density G P : ℝ) ≤ (k - 1) * Fintype.card V := by
  obtain ⟨P, hsub, hcov, hdisj, hwalk, hdens⟩ :=
    exists_partition_finset G (N := Fintype.card V) hk Finset.univ (by simp)
  refine ⟨P, ⟨fun p hp => (hsub p hp).1, fun v => hcov v (Finset.mem_univ v), hdisj, ?_, ?_⟩,
    by simpa using hdens⟩
  · intro p hp
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨⟨p.1, (hsub p hp).1⟩, fun u => let ⟨w, _⟩ := hwalk p hp _ u rfl; ⟨w⟩⟩
  · intro p hp u c hc
    obtain ⟨w, hw⟩ := hwalk p hp c u hc
    rw [SimpleGraph.dist_comm]
    exact (Nat.cast_le.2 (SimpleGraph.dist_le w)).trans hw

end External.Awerbuch1985
