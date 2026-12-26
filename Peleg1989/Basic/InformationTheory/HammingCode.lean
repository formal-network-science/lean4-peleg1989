module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic

/-! # Dominating sets of the binary words from Hamming codes

Label the positions of the binary words with elements of an abelian group in which `t + t = 0`. The
syndrome of a word is the sum of the labels of the positions that hold a one, so that a change of
one position changes the syndrome by the label of the position. When every nonzero element of the
group is a label, the words of syndrome zero dominate: a word of syndrome `s ≠ 0` reaches syndrome
zero by the change of a position with the label `s`. This is the Hamming code, up to positions with
the label zero, and it has the share `1 / 2^k` of the words for a group with `2^k` elements. -/

@[expose] public section

namespace HammingCode

open Finset Function

variable {ι K : Type*} [Fintype ι]

/-- The syndrome of the binary word `x` for the labels `v` of its positions: the sum of the labels
of the positions that hold a one. -/
def syndrome [AddCommMonoid K] (v : ι → K) (x : ι → Bool) : K := ∑ i, if x i then v i else 0

/-- A change of the position `i` changes the syndrome by the label of `i`. -/
theorem syndrome_flip [DecidableEq ι] [AddCommGroup K] (hK : ∀ t : K, t + t = 0) (v : ι → K)
    (x : ι → Bool) (i : ι) : syndrome v (update x i (!x i)) = syndrome v x + v i := by
  have h : v i = ∑ j, if j = i then v i else 0 := by simp
  rw [syndrome, syndrome, h, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst hj
    cases hx : x j <;> simp [hK]
  · simp [hj]

/-- When every nonzero element of the group `K` is the label of a position, at most the share
`1 / |K|` of all words have syndrome zero: such a word, with one position of label `t` changed for
each `t ≠ 0`, gives `|K|` words with different syndromes, and different words of syndrome zero give
different words. -/
theorem card_syndrome_eq_zero_mul_le [DecidableEq ι] [Fintype K] [DecidableEq K] [AddCommGroup K]
    (hK : ∀ t : K, t + t = 0) {v : ι → K} (hv : ∀ t ≠ 0, ∃ i, v i = t) :
    #{x : ι → Bool | syndrome v x = 0} * Fintype.card K ≤ 2 ^ Fintype.card ι := by
  choose i hi using hv
  let f : (ι → Bool) × K → ι → Bool := fun p =>
    if h : p.2 = 0 then p.1 else update p.1 (i p.2 h) (!p.1 (i p.2 h))
  have hf : ∀ p : (ι → Bool) × K, syndrome v p.1 = 0 → syndrome v (f p) = p.2 := by
    rintro ⟨x, t⟩ hx
    by_cases ht : t = 0
    · simpa [f, ht] using hx
    · simp only [f, ht, dite_false]
      rw [syndrome_flip hK, hx, zero_add, hi t ht]
  have hinj : Set.InjOn f (({x : ι → Bool | syndrome v x = 0} : Finset _) ×ˢ (univ : Finset K) :
      Finset _) := by
    rintro ⟨x, t⟩ hx ⟨y, u⟩ hy h
    have hx' : syndrome v x = 0 := by simpa using hx
    have hy' : syndrome v y = 0 := by simpa using hy
    obtain rfl : t = u := (hf (x, t) hx').symm.trans ((congrArg _ h).trans (hf (y, u) hy'))
    by_cases ht : t = 0
    · simpa [f, ht] using h
    · simp only [f, ht, dite_false] at h
      have hflip : ∀ z : ι → Bool,
          update (update z (i t ht) (!z (i t ht))) (i t ht)
            (!update z (i t ht) (!z (i t ht)) (i t ht)) = z := by
        intro z
        simp
      rw [Prod.mk.injEq]
      exact ⟨by rw [← hflip x, h, hflip y], rfl⟩
  calc #{x : ι → Bool | syndrome v x = 0} * Fintype.card K
      = #((({x : ι → Bool | syndrome v x = 0} : Finset _) ×ˢ (univ : Finset K)).image f) := by
        rw [card_image_of_injOn hinj, card_product, card_univ]
    _ ≤ Fintype.card (ι → Bool) := card_le_univ _
    _ = 2 ^ Fintype.card ι := by simp

/-- **A sparse dominating set of the binary words.** For every `a` there is a set `D` of binary
words of length `a`, with `|D| (a + 1) ≤ 2 · 2^a`, such that every word is in `D` or differs in one
position from a word of `D`. For `2^k ≤ a + 1 < 2^{k + 1}`, `D` is the Hamming code of length
`2^k - 1` on that many of the positions, with the other positions free: its density is `1 / 2^k`. -/
theorem exists_dominating_words (a : ℕ) :
    ∃ D : Finset (Fin a → Bool), #D * (a + 1) ≤ 2 * 2 ^ a ∧
      ∀ x, ∃ y ∈ D, x = y ∨ ∃ i, y = update x i (!x i) := by
  let k := Nat.log 2 (a + 1)
  have hk₁ : 2 ^ k ≤ a + 1 := Nat.pow_log_le_self 2 (by omega)
  have hk₂ : a + 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
  let K := Fin k → ZMod 2
  have hK : ∀ t : K, t + t = 0 := fun t => funext fun j => CharTwo.add_self_eq_zero (t j)
  have hcard : Fintype.card K = 2 ^ k := by simp [K, ZMod.card]
  have hle : Fintype.card {t : K // t ≠ 0} ≤ Fintype.card (Fin a) := by
    rw [Fintype.card_subtype_compl, hcard, Fintype.card_fin]
    simp
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let v : Fin a → K := extend e Subtype.val 0
  have hv : ∀ t ≠ 0, ∃ i, v i = t := fun t ht => ⟨e ⟨t, ht⟩, e.injective.extend_apply _ _ _⟩
  refine ⟨({x | syndrome v x = 0} : Finset _), ?_, fun x => ?_⟩
  · have h := card_syndrome_eq_zero_mul_le hK hv
    rw [hcard, Fintype.card_fin] at h
    calc _ ≤ #{x : Fin a → Bool | syndrome v x = 0} * 2 ^ (k + 1) := by gcongr
      _ = 2 * (#{x : Fin a → Bool | syndrome v x = 0} * 2 ^ k) := by
          rw [pow_succ, mul_comm 2, mul_assoc]
      _ ≤ 2 * 2 ^ a := by gcongr
  · by_cases hx : syndrome v x = 0
    · exact ⟨x, by simpa using hx, Or.inl rfl⟩
    · obtain ⟨i, hi⟩ := hv _ hx
      refine ⟨update x i (!x i), ?_, Or.inr ⟨i, rfl⟩⟩
      simp [syndrome_flip hK, hi, hK]

end HammingCode
