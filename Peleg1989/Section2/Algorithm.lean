module

public import Peleg1989.Section2.UpperBound

/-! # Section 2: constructing the spanners in polynomial time

The words "polynomial-time-constructable" of Lemma 2.3, Theorem 2.4 and Corollaries 2.5 and 2.6. A
real number `k` is not an input of an algorithm: the ratio `k = a / b` of two integers is. -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding

/-- The clusters listed in `L`, each with its center, as clusters of the graph with the vertices
listed in `X`. Clusters whose center is not listed in `X` are left out. -/
noncomputable def clustersOfList (X : List ℕ) (L : List (ℕ × List ℕ)) :
    Finset ({v // v ∈ X} × Finset {v // v ∈ X}) :=
  open scoped Classical in
  Finset.univ.filter fun p => ∃ c ∈ L, c.1 = p.1.val ∧ ∀ v : {v // v ∈ X}, v ∈ p.2 ↔ v.val ∈ c.2

/-- **Lemma 2.3** (`lem:2.3`), the construction: a polynomial-time algorithm computes, from a graph
and `k = a / b` with `1 < k < n`, a `(log_k n)`-partition with density at most `(k - 1) n`. -/
theorem lemma2_3_polyTime :
    ∃ f : GraphData × ℕ × ℕ → List (ℕ × List ℕ),
      PolyTime f encInstance (encList (encProd encNat (encList encNat))) ∧
      ∀ (x : GraphData) (a b : ℕ), 0 < b → b < a → a < b * Nat.card {v // v ∈ x.1} →
        IsClusterPartition (graph x) (Real.logb (a / b) (Nat.card {v // v ∈ x.1}))
          (clustersOfList x.1 (f (x, a, b))) ∧
        (density (graph x) (clustersOfList x.1 (f (x, a, b))) : ℝ) ≤
          (a / b - 1) * Nat.card {v // v ∈ x.1} := by
  sorry

/-- **Theorem 2.4** (`thm:2.4`), the construction: a polynomial-time algorithm computes, from a
graph and `k = a / b` with `1 < k < n`, the edges of a `(4 log_k n + 1)`-spanner with at most `k n`
edges. -/
theorem theorem2_4_polyTime :
    ∃ f : GraphData × ℕ × ℕ → List (ℕ × ℕ), PolyTime f encInstance encEdges ∧
      ∀ (x : GraphData) (a b : ℕ), 0 < b → b < a → a < b * Nat.card {v // v ∈ x.1} →
        IsSpanner (graph x) (graph (x.1, f (x, a, b)))
          (4 * Real.logb (a / b) (Nat.card {v // v ∈ x.1}) + 1) ∧
        ((graph (x.1, f (x, a, b))).edgeSet.ncard : ℝ) ≤ a / b * Nat.card {v // v ∈ x.1} := by
  sorry

/-- **Corollary 2.5** (`cor:2.5`), the construction. -/
theorem corollary2_5_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * Real.logb 2 (Nat.card {v // v ∈ x.1}) + 1) ∧
      (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} := by
  sorry

/-- **Corollary 2.6** (`cor:2.6`), the construction: for every fixed real `r ≥ 1`, a polynomial-time
algorithm computes a `(4r + 1)`-spanner with at most `n^{1 + 1/r}` edges. -/
theorem corollary2_6_polyTime {r : ℝ} (hr : 1 ≤ r) :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * r + 1) ∧
      ((graph (x.1, f x)).edgeSet.ncard : ℝ) ≤ (Nat.card {v // v ∈ x.1} : ℝ) ^ (1 + 1 / r) := by
  sorry

end Peleg1989
