module

public import Mathlib.Data.Set.Card.Arithmetic
public import Peleg1989.Basic.Combinatorics.ShortestPathTree
public import Peleg1989.External.Awerbuch1985.Partition
public import Peleg1989.Section2.Spanner

/-! # Section 2: sparse spanners for general graphs

Lemma 2.3, Theorem 2.4 and Corollaries 2.5 and 2.6: the existence of the partitions and of the
spanners. `Peleg1989.Section2.Algorithm` constructs them in polynomial time. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*} [Fintype V]

/-- **Lemma 2.3** (`lem:2.3`). For every `n`-vertex graph `G` and for every `k > 1` there exists a
`(log_k n)`-partition `P` with density `ρ(P) ≤ (k - 1) n`. The paper states it for `1 < k < n`. -/
theorem lemma2_3 (G : SimpleGraph V) {k : ℝ} (hk : 1 < k) :
    ∃ P, IsClusterPartition G (Real.logb k (Fintype.card V)) P ∧
      (density G P : ℝ) ≤ (k - 1) * Fintype.card V :=
  External.Awerbuch1985.exists_partition G hk

/-- The stretch of the construction of Theorem 2.4. Let `P` be an `r`-partition of `G`, and let a
subgraph `G'` contain, for every cluster, paths of length at most `r` from the center to the
vertices of the cluster, and one edge between each two neighboring clusters. Then `G'` is a
`(4r + 1)`-spanner: an edge inside a cluster is replaced by a path of length at most `2r` through
the center, and an edge between two clusters by a path of length at most `4r + 1` through the two
centers. -/
theorem isSpanner_of_partition {V : Type*} {G G' : SimpleGraph V} {r : ℝ}
    {P : Finset (V × Finset V)} (hP : IsClusterPartition G r P) (hG : G' ≤ G)
    (hin : ∀ p ∈ P, ∀ u ∈ p.2, ∃ w : G'.Walk p.1 u, (w.length : ℝ) ≤ r)
    (hout : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → (∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w) →
      ∃ a ∈ p.2, ∃ b ∈ q.2, G'.Adj a b) :
    IsSpanner G G' (4 * r + 1) := by
  rw [isSpanner_iff_walk hG]
  intro u w huw
  obtain ⟨p, hp, hup⟩ := hP.exists_mem u
  obtain ⟨q, hq, hwq⟩ := hP.exists_mem w
  obtain ⟨x, hx⟩ := hin p hp u hup
  obtain ⟨y, hy⟩ := hin q hq w hwq
  have hr : 0 ≤ r := (Nat.cast_nonneg _).trans hx
  by_cases hpq : p = q
  · -- the path from `u` to `w` through the common center
    subst hpq
    refine ⟨x.reverse.append y, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, Nat.cast_add]
    linarith
  · -- the path through the center of `p`, the selected edge, and the center of `q`
    obtain ⟨a, ha, b, hb, hab⟩ := hout p hp q hq hpq ⟨u, hup, w, hwq, huw⟩
    obtain ⟨x', hx'⟩ := hin p hp a ha
    obtain ⟨y', hy'⟩ := hin q hq b hb
    refine ⟨x.reverse.append (x'.append (.cons hab (y'.reverse.append y))), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- The clusters of a partition have `n` vertices in all. -/
theorem IsClusterPartition.sum_card {G : SimpleGraph V} {r : ℝ} {P : Finset (V × Finset V)}
    (hP : IsClusterPartition G r P) : ∑ p ∈ P, p.2.card = Fintype.card V := by
  classical
  rw [← Finset.card_biUnion hP.disjoint, ← Finset.card_univ]
  congr 1
  ext v
  simpa using hP.exists_mem v

/-- The step from a partition to a spanner: a graph with an `r`-partition `P` has a
`(4r + 1)`-spanner with at most `n + ρ(P)` edges, which are those of a shortest-paths tree of each
cluster and one edge between each two neighboring clusters. -/
theorem exists_spanner_of_partition (G : SimpleGraph V) {r : ℝ} {P : Finset (V × Finset V)}
    (hP : IsClusterPartition G r P) :
    ∃ G', IsSpanner G G' (4 * r + 1) ∧ G'.edgeSet.ncard ≤ Fintype.card V + density G P := by
  classical
  -- a shortest-paths tree of each cluster, rooted at its center
  have htree : ∀ p : P, ∃ T ≤ G.induce (p.1.2 : Set V), T.IsTree ∧
      ∀ v, T.dist ⟨p.1.1, hP.center_mem p.1 p.2⟩ v =
        (G.induce (p.1.2 : Set V)).dist ⟨p.1.1, hP.center_mem p.1 p.2⟩ v := fun p =>
    (hP.connected p.1 p.2).exists_isTree_le_dist_eq _
  choose T hTle hTtree hTdist using htree
  let F (p : P) : SimpleGraph V := (T p).map (Function.Embedding.subtype _)
  -- one edge between each two neighboring clusters
  let D : Set (Sym2 (V × Finset V)) := {e | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ e = s(p, q) ∧
    ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w}
  have hsel : ∀ e : D, ∃ a : V × V, G.Adj a.1 a.2 ∧
      ∃ p q, e.1 = s(p, q) ∧ a.1 ∈ p.2 ∧ a.2 ∈ q.2 := by
    rintro ⟨_, p, hp, q, hq, -, rfl, u, hu, w, hw, huw⟩
    exact ⟨(u, w), huw, p, q, rfl, hu, hw⟩
  choose a haG ha using hsel
  let S : Set (Sym2 V) := Set.range fun e : D => s((a e).1, (a e).2)
  have hD : D.Finite := finite_neighboringPairs G P
  have : Finite D := hD
  have hle : (⨆ p, F p) ⊔ SimpleGraph.fromEdgeSet S ≤ G := by
    refine sup_le (iSup_le fun p => ?_) ?_
    · rw [SimpleGraph.map_le_iff_le_comap]
      exact hTle p
    · rw [SimpleGraph.fromEdgeSet_le]
      rintro _ ⟨⟨e, rfl⟩, -⟩
      exact haG e
  refine ⟨(⨆ p, F p) ⊔ SimpleGraph.fromEdgeSet S, isSpanner_of_partition hP hle ?_ ?_, ?_⟩
  · -- the tree of a cluster joins the center to each vertex by a path of length at most `r`
    intro p hp u hu
    obtain ⟨w, hw⟩ := (hTtree ⟨p, hp⟩).connected.exists_walk_length_eq_dist
      ⟨p.1, hP.center_mem p hp⟩ ⟨u, hu⟩
    have hFle : F ⟨p, hp⟩ ≤ (⨆ p, F p) ⊔ SimpleGraph.fromEdgeSet S :=
      (le_iSup F ⟨p, hp⟩).trans le_sup_left
    have hlen : (w.length : ℝ) ≤ r := by
      rw [hw, hTdist ⟨p, hp⟩, SimpleGraph.dist_comm]
      exact hP.dist_le p hp _ _ rfl
    refine ⟨(w.map (SimpleGraph.Embedding.map _ (T ⟨p, hp⟩)).toHom).mapLe hFle, ?_⟩
    exact (Nat.cast_le.2 ((SimpleGraph.Walk.length_mapLe _ _).trans
      (SimpleGraph.Walk.length_map _ w)).le).trans hlen
  · -- the selected edge of two neighboring clusters
    intro p hp q hq hpq huw
    have he : s(p, q) ∈ D := ⟨p, hp, q, hq, hpq, rfl, huw⟩
    have hadj : ((⨆ p, F p) ⊔ SimpleGraph.fromEdgeSet S).Adj (a ⟨_, he⟩).1 (a ⟨_, he⟩).2 :=
      Or.inr ((SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨_, rfl⟩, (haG ⟨_, he⟩).ne⟩)
    obtain ⟨p', q', h, h₁, h₂⟩ := ha ⟨_, he⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, h₁, _, h₂, hadj⟩
    · exact ⟨_, h₂, _, h₁, hadj.symm⟩
  · -- at most `n` edges of the trees, and one edge for each pair that the density counts
    have hF : (⨆ p, F p).edgeSet.ncard ≤ Fintype.card V := by
      rw [SimpleGraph.edgeSet_iSup]
      calc (⋃ p, (F p).edgeSet).ncard = (⋃ p ∈ (Finset.univ : Finset P), (F p).edgeSet).ncard := by
            simp
        _ ≤ ∑ p : P, (F p).edgeSet.ncard := Finset.set_ncard_biUnion_le _ _
        _ ≤ ∑ p : P, p.1.2.card := Finset.sum_le_sum fun p _ => by
            have h₁ : (F p).edgeSet.ncard ≤ (T p).edgeSet.ncard := by
              rw [SimpleGraph.edgeSet_map]
              exact Set.ncard_image_le (Set.toFinite _)
            have h₂ := (hTtree p).ncard_edgeSet_add_one
            rw [Nat.card_eq_card_toFinset, Finset.toFinset_coe] at h₂
            omega
        _ = ∑ p ∈ P, p.2.card := Finset.sum_coe_sort P fun p => p.2.card
        _ = Fintype.card V := hP.sum_card
    have hS : (SimpleGraph.fromEdgeSet S).edgeSet.ncard ≤ density G P := by
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      calc (S \ Sym2.diagSet).ncard ≤ S.ncard :=
            Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
        _ = ((fun e : D => s((a e).1, (a e).2)) '' Set.univ).ncard := by rw [Set.image_univ]
        _ ≤ (Set.univ : Set D).ncard := Set.ncard_image_le (Set.toFinite _)
        _ = density G P := by
            rw [Set.ncard_univ]
            rfl
    rw [SimpleGraph.edgeSet_sup]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add hF hS)

/-- **Theorem 2.4** (`thm:2.4`). For every `n`-vertex graph `G` and for every `k > 1`, there exists
a `(4 log_k n + 1)`-spanner with at most `k n` edges. The paper states it for `1 < k < n`, a range
that does not contain the `k = 2` of Corollary 2.5 when `n ≤ 2`, nor the `k = n^{1/r}` of Corollary
2.6 when `r = 1`. -/
theorem theorem2_4 (G : SimpleGraph V) {k : ℝ} (hk : 1 < k) :
    ∃ G', IsSpanner G G' (4 * Real.logb k (Fintype.card V) + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ k * Fintype.card V := by
  obtain ⟨P, hP, hdens⟩ := lemma2_3 G hk
  obtain ⟨G', hG', hcard⟩ := exists_spanner_of_partition G hP
  refine ⟨G', hG', ?_⟩
  have h : (G'.edgeSet.ncard : ℝ) ≤ Fintype.card V + density G P := by exact_mod_cast hcard
  linarith

/-- **Corollary 2.5** (`cor:2.5`). For every `n`-vertex graph `G` there exists an
`O(log n)`-spanner with `O(n)` edges. It is Theorem 2.4 with `k = 2`. -/
theorem corollary2_5 (G : SimpleGraph V) :
    ∃ G', IsSpanner G G' (4 * Real.logb 2 (Fintype.card V) + 1) ∧
      G'.edgeSet.ncard ≤ 2 * Fintype.card V := by
  obtain ⟨G', hG', hcard⟩ := theorem2_4 G one_lt_two
  exact ⟨G', hG', by exact_mod_cast hcard⟩

/-- **Corollary 2.6** (`cor:2.6`). For every `n`-vertex graph `G` and for every fixed `r ≥ 1`, there
exists a `(4r + 1)`-spanner with `O(n^{1 + 1/r})` edges. The constant of the `O` is 1. It is Theorem
2.4 with `k = n^{1/r}`. Departure from the paper: for `n ≤ 1` this `k` is not greater than 1, and
`G`, which has no edge, is its own spanner. -/
theorem corollary2_6 (G : SimpleGraph V) {r : ℝ} (hr : 1 ≤ r) :
    ∃ G', IsSpanner G G' (4 * r + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + 1 / r) := by
  rcases Nat.lt_or_ge 1 (Fintype.card V) with hn | hn
  · have hn' : (1 : ℝ) < Fintype.card V := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < Fintype.card V := by linarith
    -- `k = n ^ (1 / r)` satisfies `1 < k` and `log_k n = r`
    have hr₀ : 0 < r := by linarith
    have hk : (1 : ℝ) < (Fintype.card V : ℝ) ^ (1 / r) :=
      Real.one_lt_rpow hn' (by positivity)
    have hlog : Real.logb ((Fintype.card V : ℝ) ^ (1 / r)) (Fintype.card V) = r := by
      rw [Real.logb, Real.log_rpow hn₀]
      have := (Real.log_pos hn').ne'
      field_simp
    obtain ⟨G', hG', hcard⟩ := theorem2_4 G hk
    rw [hlog] at hG'
    refine ⟨G', hG', hcard.trans_eq ?_⟩
    rw [add_comm, Real.rpow_add hn₀, Real.rpow_one]
  · -- a graph with at most one vertex has no edge
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.1 hn
    obtain rfl : G = ⊥ := Subsingleton.elim _ _
    refine ⟨⊥, isSpanner_self ⊥ (by linarith), ?_⟩
    rw [SimpleGraph.edgeSet_bot, Set.ncard_empty, Nat.cast_zero]
    positivity

end Peleg1989
