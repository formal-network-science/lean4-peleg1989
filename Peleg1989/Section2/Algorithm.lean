module

public import Peleg1989.Section2.Algorithm.Correctness
public import Peleg1989.Section2.Algorithm.PolyTime
public import Peleg1989.Section2.Algorithm.RatioTest
public import Peleg1989.Section2.UpperBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! # Section 2: constructing the spanners in polynomial time

The words "polynomial-time-constructable" of Lemma 2.3, Theorem 2.4 and Corollaries 2.5 and 2.6. A
real number `k` is not an input of an algorithm: the ratio `k = a / b` of two integers is. The
algorithm is the growth of balls on lists of `Peleg1989.Section2.Algorithm.BallGrowing`. -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime BallGrowing

/-- The clusters listed in `L`, each with its center, as clusters of the graph with the vertices
listed in `X`. Clusters whose center is not listed in `X` are left out. -/
noncomputable def clustersOfList (X : List ℕ) (L : List (ℕ × List ℕ)) :
    Finset ({v // v ∈ X} × Finset {v // v ∈ X}) :=
  open scoped Classical in
  Finset.univ.filter fun p => ∃ c ∈ L, c.1 = p.1.val ∧ ∀ v : {v // v ∈ X}, v ∈ p.2 ↔ v.val ∈ c.2

/-- The clusters of a list are its entries, as sets of vertices of the graph. -/
theorem mem_clustersOfList {X : List ℕ} {L : List (ℕ × List ℕ)}
    {p : {v // v ∈ X} × Finset {v // v ∈ X}} : p ∈ clustersOfList X L ↔
      ∃ c ∈ L, c.1 = p.1.val ∧ ∀ v : {v // v ∈ X}, v ∈ p.2 ↔ v.val ∈ c.2 := by
  simp [clustersOfList]

/-- An input `(x, a, b)` with `0 < b < a` gives a number `k = a / b` greater than 1. -/
private theorem one_lt_ratio {a b : ℕ} (hb : 0 < b) (hab : b < a) : (1 : ℝ) < a / b := by
  rw [one_lt_div (by exact_mod_cast hb)]
  exact_mod_cast hab

/-- **Lemma 2.3** (`lem:2.3.alg`), the construction: a polynomial-time algorithm computes, from a graph
and `k = a / b` with `1 < k < n`, a `(log_k n)`-partition with density at most `(k - 1) n`. -/
theorem lemma2_3_polyTime :
    ∃ f : GraphData × ℕ × ℕ → List (ℕ × List ℕ),
      PolyTime f encInstance (encList (encProd encNat (encList encNat))) ∧
      ∀ (x : GraphData) (a b : ℕ), 0 < b → b < a → a < b * Nat.card {v // v ∈ x.1} →
        IsClusterPartition (graph x) (Real.logb (a / b) (Nat.card {v // v ∈ x.1}))
          (clustersOfList x.1 (f (x, a, b))) ∧
        (density (graph x) (clustersOfList x.1 (f (x, a, b))) : ℝ) ≤
          (a / b - 1) * Nat.card {v // v ∈ x.1} := by
  refine ⟨fun y => (clusters y.1 (ratioTest y.2.1 y.2.2)).map fun C => (C.1, verts C.2),
    polyTime_iff.2 ?_, fun x a b hb hab _ => ?_⟩
  · have hL := computableInPolyTime_clusters (enc := encInstance) (g := fun y => y.1)
      (stop := fun y => ratioTest y.2.1 y.2.2) (fst _ _)
      (computableInPolyTime_ratioTest (snd _ _).fst' (snd _ _).snd')
    exact (map ((fst _ _).prod (computableInPolyTime_verts (snd _ _)))).comp hL
  · have hk := one_lt_ratio hb hab
    have hP : ∀ p, p ∈ clustersOfList x.1
        ((clusters x (ratioTest a b)).map fun C => (C.1, verts C.2)) ↔
        ∃ C ∈ clusters x (ratioTest a b), C.1 = p.1.val ∧
          ∀ v : {v // v ∈ x.1}, v ∈ p.2 ↔ v.val ∈ verts C.2 := fun p => by
      simp only [mem_clustersOfList, List.mem_map, exists_exists_and_eq_and]
    exact ⟨isClusterPartition_clusters (isRatioTest_ratioTest hb) hk.le
      (fun _ hj h => le_logb_of_pow_le hk hj h) hP,
      density_clusters_le (isRatioTest_ratioTest hb) hk.le hP⟩

/-- **Theorem 2.4** (`thm:2.4.alg`), the construction: a polynomial-time algorithm computes, from a
graph and `k = a / b` with `1 < k < n`, the edges of a `(4 log_k n + 1)`-spanner with at most `k n`
edges. -/
theorem theorem2_4_polyTime :
    ∃ f : GraphData × ℕ × ℕ → List (ℕ × ℕ), PolyTime f encInstance encEdges ∧
      ∀ (x : GraphData) (a b : ℕ), 0 < b → b < a → a < b * Nat.card {v // v ∈ x.1} →
        IsSpanner (graph x) (graph (x.1, f (x, a, b)))
          (4 * Real.logb (a / b) (Nat.card {v // v ∈ x.1}) + 1) ∧
        ((graph (x.1, f (x, a, b))).edgeSet.ncard : ℝ) ≤ a / b * Nat.card {v // v ∈ x.1} := by
  refine ⟨fun y => spannerEdges y.1 (ratioTest y.2.1 y.2.2), polyTime_iff.2 ?_,
    fun x a b hb hab _ => ?_⟩
  · exact computableInPolyTime_spannerEdges (enc := encInstance) (g := fun y => y.1)
      (stop := fun y => ratioTest y.2.1 y.2.2) (fst _ _)
      (computableInPolyTime_ratioTest (snd _ _).fst' (snd _ _).snd')
  · have hk := one_lt_ratio hb hab
    exact ⟨isSpanner_spannerEdges (isRatioTest_ratioTest hb) hk.le
      fun _ hj h => le_logb_of_pow_le hk hj h,
      ncard_spannerEdges_le (isRatioTest_ratioTest hb) hk.le⟩

/-- **Corollary 2.5** (`cor:2.5.alg`), the construction: the algorithm of Theorem 2.4 with `k = 2`. Its
bounds do not need `k < n`, so that graphs with at most two vertices are not a separate case. -/
theorem corollary2_5_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * Real.logb 2 (Nat.card {v // v ∈ x.1}) + 1) ∧
      (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} := by
  have htest : IsRatioTest (ratioTest 2 1) 2 := by
    simpa using isRatioTest_ratioTest (a := 2) (b := 1) one_pos
  refine ⟨fun x => spannerEdges x (ratioTest 2 1), polyTime_iff.2 ?_, fun x => ⟨?_, ?_⟩⟩
  · exact computableInPolyTime_spannerEdges id'
      (computableInPolyTime_ratioTest (const 2) (const 1))
  · exact isSpanner_spannerEdges htest one_le_two
      fun _ hj h => le_logb_of_pow_le one_lt_two hj h
  · exact_mod_cast ncard_spannerEdges_le (x := x) htest one_le_two

/-- **Corollary 2.6** (`cor:2.6.alg`), the construction: for every fixed real `r ≥ 1`, a polynomial-time
algorithm computes a `(4r + 1)`-spanner with at most `n^{1 + 1/r}` edges.

Departure from the paper: the paper takes `k = n^{1/r}`, but an algorithm cannot compare numbers
with `n^{1/r}` for every real number `r`. The algorithm takes `k = n^{d/m}` for a fraction `m / d`
with `r ≤ m / d < ⌊r⌋ + 1`. The radius `j` of a cluster is an integer with `k^j ≤ n`, so that
`j ≤ m / d` gives `j ≤ r`, and `k n ≤ n^{1 + 1/r}`. -/
theorem corollary2_6_polyTime {r : ℝ} (hr : 1 ≤ r) :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * r + 1) ∧
      ((graph (x.1, f x)).edgeSet.ncard : ℝ) ≤ (Nat.card {v // v ∈ x.1} : ℝ) ^ (1 + 1 / r) := by
  obtain ⟨m, d, hm, hd, hrm, hmr⟩ := exists_fraction hr
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  refine ⟨fun x => spannerEdges x (powTest d m x.1.eraseDups.length), polyTime_iff.2 ?_,
    fun x => ?_⟩
  · have hX : ComputableInPolyTime (fun x : GraphData => x.1.eraseDups) encGraph encVerts :=
      eraseDupsByWithInput (r := fun _ a b => a == b) (fst _ _) (by fun_prop)
    exact computableInPolyTime_spannerEdges id' (computableInPolyTime_powTest d m
      (unary_to_binary.comp ((length_list _).comp hX)))
  · beta_reduce
    rw [length_eraseDups_eq_natCard]
    set n := Nat.card {v // v ∈ x.1} with hn
    have htest := isRatioTest_powTest (d := d) hm n
    obtain hn₀ | hn₀ := n.eq_zero_or_pos
    · -- A graph without vertices is its own spanner.
      have : IsEmpty {v // v ∈ x.1} := (Nat.card_eq_zero.1 (hn ▸ hn₀)).resolve_right
        (not_infinite_iff_finite.2 inferInstance)
      rw [Subsingleton.elim (graph (x.1, spannerEdges x (powTest d m n))) (graph x),
        Set.eq_empty_of_isEmpty (graph x).edgeSet, Set.ncard_empty, Nat.cast_zero]
      exact ⟨isSpanner_self _ (by linarith), Real.rpow_nonneg (Nat.cast_nonneg _) _⟩
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hk : (1 : ℝ) ≤ (n : ℝ) ^ ((d : ℝ) / m) := Real.one_le_rpow hn₁ (by positivity)
    refine ⟨isSpanner_spannerEdges htest hk fun j hj h => le_of_rpow_pow_le hr₀.le hm hd hmr hj h,
      (ncard_spannerEdges_le htest hk).trans ?_⟩
    have hexp : (d : ℝ) / m ≤ 1 / r := by
      rw [← one_div_div]
      exact one_div_le_one_div_of_le hr₀ hrm
    calc (n : ℝ) ^ ((d : ℝ) / m) * n = (n : ℝ) ^ ((d : ℝ) / m + 1) := by
          rw [Real.rpow_add_one (by positivity)]
      _ ≤ (n : ℝ) ^ (1 + 1 / r) := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)

end Peleg1989
