module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Data.Set.Card
public import Peleg1989.Basic.LargeGirth

/-! # Bollobás 1978: dense graphs of large girth -/

@[expose] public section

namespace External.Bollobas1978

/-- The complete graph on `n ≥ 2` vertices has at least `n² / 4` edges. -/
private theorem sq_le_ncard_edgeSet_top {n : ℕ} (hn : 2 ≤ n) :
    1 / 4 * (n : ℝ) ^ 2 ≤ (⊤ : SimpleGraph (Fin n)).edgeSet.ncard := by
  classical
  have hcard : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [hcard, Nat.cast_choose_two]
  nlinarith

/-- If `k < r`, then for all large `n` the integer `D = ⌈n ^ (1 / r)⌉` satisfies
`1 + D + ⋯ + D ^ k ≤ n / 2`. -/
private theorem exists_sum_pow_ceil_le {r : ℝ} {k : ℕ} (hr : 0 < r) (hk : (k : ℝ) < r) :
    ∃ N : ℕ, ∀ n ≥ N,
      ((∑ i ∈ Finset.range (k + 1), ⌈(n : ℝ) ^ (1 / r)⌉₊ ^ i : ℕ) : ℝ) ≤ n / 2 := by
  have hpos : 0 < 1 - k / r := by rw [sub_pos, div_lt_one hr]; exact hk
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((k + 1) * 2 ^ (k + 1) : ℝ))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
  have hN' : (k + 1) * 2 ^ (k + 1) ≤ (n : ℝ) ^ (1 - k / r) := hN n ((le_max_left N 1).trans hn)
  set x : ℝ := (n : ℝ) ^ (1 / r) with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
  have hD1 : 1 ≤ ⌈x⌉₊ := Nat.one_le_ceil_iff.2 (one_pos.trans_le hx1)
  have hD2 : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := (Nat.ceil_lt_add_one (zero_le_one.trans hx1)).le
    linarith
  have hsum : ∑ i ∈ Finset.range (k + 1), ⌈x⌉₊ ^ i ≤ (k + 1) * ⌈x⌉₊ ^ k := by
    calc ∑ i ∈ Finset.range (k + 1), ⌈x⌉₊ ^ i ≤ ∑ _i ∈ Finset.range (k + 1), ⌈x⌉₊ ^ k :=
          Finset.sum_le_sum fun i hi ↦
            Nat.pow_le_pow_right hD1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      _ = (k + 1) * ⌈x⌉₊ ^ k := by simp
  have hxk : x ^ k * (n : ℝ) ^ (1 - k / r) = n := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0]
    rw [show 1 / r * (k : ℝ) + (1 - k / r) = 1 by ring, Real.rpow_one]
  calc ((∑ i ∈ Finset.range (k + 1), ⌈x⌉₊ ^ i : ℕ) : ℝ) ≤ ((k + 1) * ⌈x⌉₊ ^ k : ℕ) := by
        exact_mod_cast hsum
    _ = (k + 1) * (⌈x⌉₊ : ℝ) ^ k := by push_cast; ring
    _ ≤ (k + 1) * (2 * x) ^ k := by gcongr
    _ = x ^ k * ((k + 1) * 2 ^ (k + 1)) / 2 := by rw [mul_pow, pow_succ]; ring
    _ ≤ x ^ k * (n : ℝ) ^ (1 - k / r) / 2 := by gcongr
    _ = n / 2 := by rw [hxk]

/-- Bollobás (*Extremal Graph Theory*, 1978), cited as Lemma 2.7: for every `r ≥ 1`
there are, for all large `n`, `n`-vertex graphs with girth `g ≥ r` and at least
`(1/4) n^{1 + 1/r}` edges. They can be taken connected.

Proof (not necessarily the source's): a maximality argument, elementary and without probability. For
`r ≤ 3` the complete graph serves: its girth is at least `3`, and it has `n (n - 1) / 2 ≥ n² / 4`
edges. For `r > 3` put `R = ⌈r⌉` and `D = ⌈n^{1/r}⌉`, and let `G₀` be a maximal graph among those of
girth at least `R` whose degrees are at most `D`. Two vertices of degree less than `D` are at
distance at most `R - 2` in `G₀`: otherwise the edge between them could be added, since it would
create only cycles of length at least `R`. So the vertices of degree less than `D` lie in one ball
of radius `R - 2`, which has at most `1 + D + ⋯ + D^{R-2} ≤ (R - 1) D^{R-2}` vertices. This is of
the order of `n^{(R-2)/r}` with `(R - 2)/r < 1`, hence at most `n/2` for large `n`. The other
vertices, at least `n/2` in number, have degree `D`, and `G₀` has at least `D n / 4 ≥ (1/4) n^{1 +
1/r}` edges. Finally `G₀` is extended to a maximal graph of girth at least `R`, which is connected,
because an edge added between two components lies on no cycle. -/
theorem exists_girth_ge {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧ (⌈r⌉₊ : ℕ∞) ≤ G.egirth ∧
      1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G.edgeSet.ncard := by
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain hr3 | hr3 := le_or_gt r 3
  · refine ⟨2, fun n hn ↦ ⟨⊤, ?_, ?_, ?_⟩⟩
    · have : Nonempty (Fin n) := ⟨⟨0, by lia⟩⟩
      exact SimpleGraph.connected_top
    · have h3 : ⌈r⌉₊ ≤ 3 := Nat.ceil_le.2 (by exact_mod_cast hr3)
      exact le_trans (by exact_mod_cast h3) SimpleGraph.three_le_egirth
    · refine le_trans ?_ (sq_le_ncard_edgeSet_top hn)
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast one_le_two.trans hn
      have hexp : 1 + 1 / r ≤ (2 : ℕ) := by
        have := (div_le_one hr0).2 hr
        push_cast
        linarith
      rw [← Real.rpow_natCast]
      gcongr
  · -- `k = R - 2`, the radius of the ball.
    obtain ⟨k, hk⟩ : ∃ k, ⌈r⌉₊ = k + 2 :=
      Nat.exists_eq_add_of_le' (Nat.lt_ceil.2 (by push_cast; linarith)).le
    have hk1 : 1 ≤ k := by
      have : 3 < ⌈r⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hr3)
      lia
    have hkr : (k : ℝ) < r := by
      have := Nat.ceil_lt_add_one hr0.le
      rw [hk] at this
      push_cast at this
      linarith
    obtain ⟨N, hN⟩ := exists_sum_pow_ceil_le hr0 hkr
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : Nonempty (Fin n) := ⟨⟨0, hn1⟩⟩
    obtain ⟨G, hconn, hgirth, hcard⟩ :=
      Peleg1989.exists_connected_le_egirth_mul_card_le (V := Fin n) ⌈(n : ℝ) ^ (1 / r)⌉₊ hk1
    refine ⟨G, hconn, hk ▸ hgirth, ?_⟩
    have hball := hN n ((le_max_left N 1).trans hn)
    rw [Fintype.card_fin] at hcard
    have hcard' : (⌈(n : ℝ) ^ (1 / r)⌉₊ : ℝ) * n ≤ 2 * G.edgeSet.ncard + ⌈(n : ℝ) ^ (1 / r)⌉₊ *
        ((∑ i ∈ Finset.range (k + 1), ⌈(n : ℝ) ^ (1 / r)⌉₊ ^ i : ℕ) : ℝ) := by
      exact_mod_cast hcard
    have hD : (n : ℝ) ^ (1 / r) ≤ ⌈(n : ℝ) ^ (1 / r)⌉₊ := Nat.le_ceil _
    have hmul := mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg (α := ℝ) ⌈(n : ℝ) ^ (1 / r)⌉₊)
    have hmul' := mul_le_mul_of_nonneg_right hD hn0.le
    rw [Real.rpow_add hn0, Real.rpow_one]
    linarith

end External.Bollobas1978
