module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Peleg1989.Section2.Algorithm.Ball
public import Peleg1989.Section2.Algorithm.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-! # The tests of the growth

The algorithm compares `|B_{j+1}| ≤ k |B_j|` with integers. For `k = a / b` the test is
`b |B_{j+1}| ≤ a |B_j|` (`Peleg1989.BallGrowing.ratioTest`). For `k = n ^ (d / m)`, with fixed
positive integers `d` and `m`, it is `|B_{j+1}| ^ m ≤ n ^ d |B_j| ^ m`
(`Peleg1989.BallGrowing.powTest`). Both are computable in polynomial time. The lemmas on the numbers
`j` with `k ^ j ≤ n` bound the radius of the clusters. -/

@[expose] public section

namespace Peleg1989.BallGrowing

open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

/-! ### A ratio of two integers -/

/-- The test `s' ≤ (a / b) s`, with integers. -/
def ratioTest (a b s' s : ℕ) : Bool := decide (b * s' ≤ a * s)

/-- The integer test compares the ratio with `a / b`. -/
theorem isRatioTest_ratioTest {a b : ℕ} (hb : 0 < b) :
    IsRatioTest (ratioTest a b) ((a : ℝ) / b) := fun s' s => by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [ratioTest, decide_eq_true_eq, div_mul_eq_mul_div, le_div_iff₀ hb', mul_comm (s' : ℝ)]
  exact_mod_cast Iff.rfl

/-- The test for `k = a / b` is computable in polynomial time from `a`, `b` and the two sizes. -/
theorem computableInPolyTime_ratioTest {a b : γ → ℕ} (ha : ComputableInPolyTime a enc encNat)
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => ratioTest (a p.1.1) (b p.1.1) p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool :=
  binary_le' (binary_mul' (hb.comp (fst _ _).fst') (fst _ _).snd')
    (binary_mul' (ha.comp (fst _ _).fst') (snd _ _))

/-- The numbers `j` with `k ^ j ≤ n` are at most `log_k n`. -/
theorem le_logb_of_pow_le {k : ℝ} (hk : 1 < k) {j n : ℕ} (hj : j < n) (h : k ^ j ≤ n) :
    (j : ℝ) ≤ Real.logb k n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le j).trans_lt hj
  rwa [Real.le_logb_iff_rpow_le hk hn, Real.rpow_natCast]

/-! ### A power of the number of vertices -/

/-- The test `s' ≤ n ^ (d / m) s`, with integers. -/
def powTest (d m n s' s : ℕ) : Bool := decide (s' ^ m ≤ n ^ d * s ^ m)

/-- The integer test compares the ratio with `n ^ (d / m)`. -/
theorem isRatioTest_powTest {d m : ℕ} (hm : 0 < m) (n : ℕ) :
    IsRatioTest (powTest d m n) ((n : ℝ) ^ ((d : ℝ) / m)) := fun s' s => by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [powTest, decide_eq_true_eq, ← pow_le_pow_iff_left₀ (Nat.cast_nonneg s')
    (mul_nonneg (Real.rpow_nonneg hn _) (Nat.cast_nonneg s)) hm.ne', mul_pow,
    ← Real.rpow_mul_natCast hn, div_mul_cancel₀ _ hm', Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- The test for `k = n ^ (d / m)`, with fixed `d` and `m`, is computable in polynomial time from
`n` and the two sizes. -/
theorem computableInPolyTime_powTest (d m : ℕ) {n : γ → ℕ}
    (hn : ComputableInPolyTime n enc encNat) :
    ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => powTest d m (n p.1.1) p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool :=
  binary_le' (binary_pow' (fst _ _).snd' (const m))
    (binary_mul' (binary_pow' (hn.comp (fst _ _).fst') (const d)) (binary_pow' (snd _ _) (const m)))

/-- For every real number `r ≥ 1` there is a fraction `m / d` with `r ≤ m / d < ⌊r⌋ + 1`. -/
theorem exists_fraction {r : ℝ} (hr : 1 ≤ r) :
    ∃ m d : ℕ, 0 < m ∧ 0 < d ∧ r ≤ (m : ℝ) / d ∧ (m : ℝ) / d < ⌊r⌋₊ + 1 := by
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (Nat.lt_floor_add_one r)
  have hq : 0 < q := by exact_mod_cast (zero_lt_one.trans_le hr).trans hq₁
  have hcast : ((q.num.toNat : ℝ) / q.den) = q := by
    have h : (q.num : ℝ) = q.num.toNat := by
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.2 hq.le)).symm
    rw [Rat.cast_def, h]
  refine ⟨q.num.toNat, q.den, ?_, q.den_pos, ?_, ?_⟩
  · have := Rat.num_pos.2 hq
    omega
  · rw [hcast]
    exact hq₁.le
  · rwa [hcast]

/-- When `k = n ^ (d / m)` with `m / d < ⌊r⌋ + 1`, the numbers `j < n` with `k ^ j ≤ n` are at most
`r`. -/
theorem le_of_rpow_pow_le {r : ℝ} (hr : 0 ≤ r) {m d j n : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hmd : (m : ℝ) / d < ⌊r⌋₊ + 1) (hj : j < n) (h : ((n : ℝ) ^ ((d : ℝ) / m)) ^ j ≤ n) :
    (j : ℝ) ≤ r := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain rfl | hj₀ := j.eq_zero_or_pos
  · simpa using hr
  · have hn : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have h₁ : (d : ℝ) / m * j ≤ 1 := by
      rw [← Real.rpow_mul_natCast (zero_le_one.trans hn.le)] at h
      exact (Real.rpow_le_rpow_left_iff hn).1 (by rwa [Real.rpow_one])
    have h₂ : (j : ℝ) ≤ m / d := by
      rw [le_div_iff₀ hd']
      rw [div_mul_eq_mul_div, div_le_one hm'] at h₁
      linarith
    have h₃ : j < ⌊r⌋₊ + 1 := by exact_mod_cast h₂.trans_lt hmd
    exact le_trans (by exact_mod_cast Nat.lt_succ_iff.1 h₃) (Nat.floor_le hr)

end Peleg1989.BallGrowing
