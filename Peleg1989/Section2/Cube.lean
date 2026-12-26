module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Peleg1989.Basic.Combinatorics.DegreeSum
public import Peleg1989.Basic.InformationTheory.HammingCode
public import Peleg1989.Defs
import CslibFrontier.Foundations.Data.Hamming

/-! # Section 2: the cubes

The neighbors of a word of the `d`-dimensional cube are the words obtained from it by a change of
one position. Hence the cube is regular of degree `d`, the parity of the number of ones is a
coloring with two colors, and the `(a + b)`-dimensional cube is the box product of the
`a`-dimensional and the `b`-dimensional cubes. -/

@[expose] public section

namespace Peleg1989

open Function

/-- Two words are adjacent in the cube iff the second is the first with one position changed. -/
theorem cube_adj_iff {d : ℕ} {x y : Fin d → Bool} :
    (cube d).Adj x y ↔ ∃ i, y = update x i (!x i) := by
  constructor
  · intro h
    obtain ⟨i, hi, -⟩ := hammingDist_eq_one_iff.1 h
    exact ⟨i, (update_not_eq_of_hammingDist_le_one (le_of_eq h) hi).symm⟩
  · rintro ⟨i, rfl⟩
    exact hammingDist_update_of_ne (by simp)

/-- A word is adjacent in the cube to the word with the position `i` changed. -/
theorem cube_adj_flip {d : ℕ} (x : Fin d → Bool) (i : Fin d) :
    (cube d).Adj x (update x i (!x i)) :=
  cube_adj_iff.2 ⟨i, rfl⟩

/-- Changes of different positions of a word give different words. -/
theorem cube_flip_injective {d : ℕ} (x : Fin d → Bool) :
    Injective fun i => update x i (!x i) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [hij] at this

/-- The `d`-dimensional cube is regular of degree `d`. -/
theorem ncard_neighborSet_cube {d : ℕ} (x : Fin d → Bool) :
    ((cube d).neighborSet x).ncard = d := by
  have h : (cube d).neighborSet x = Set.range fun i => update x i (!x i) := by
    ext y
    simp [cube_adj_iff, eq_comm]
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ (cube_flip_injective x), Set.ncard_univ,
    Nat.card_fin]

/-- Twice the number of the edges of the `d`-dimensional cube is `d 2^d`. -/
theorem two_mul_ncard_edgeSet_cube (d : ℕ) : 2 * (cube d).edgeSet.ncard = d * 2 ^ d := by
  rw [← SimpleGraph.sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet]
  simp [ncard_neighborSet_cube, mul_comm, -SimpleGraph.ncard_neighborSet]

/-- The parity of the number of ones of a word (its syndrome when every position has the label one)
is a coloring of the cube with two colors. -/
def cubeColoring (d : ℕ) : (cube d).Coloring Bool :=
  SimpleGraph.Coloring.mk
    (fun x => decide (HammingCode.syndrome (fun _ => (1 : ZMod 2)) x = 0)) (by
      intro x y h
      obtain ⟨i, rfl⟩ := cube_adj_iff.1 h
      rw [HammingCode.syndrome_flip (by decide)]
      generalize HammingCode.syndrome (fun _ => (1 : ZMod 2)) x = t
      revert t
      decide)

/-- Every closed walk of the cube has even length: a cycle of the cube has at least four vertices.
-/
theorem four_le_egirth_cube (d : ℕ) : 4 ≤ (cube d).egirth := by
  rw [SimpleGraph.le_egirth]
  intro x w hw
  have h₁ := hw.three_le_length
  have h₂ : Even w.length := ((cubeColoring d).even_length_iff_congr w).2 Iff.rfl
  have h₃ : 4 ≤ w.length := by
    rcases h₂ with ⟨k, hk⟩
    omega
  exact_mod_cast h₃

/-- The distance of two words is the sum of the distances of their first parts and of their last
parts. -/
theorem hammingDist_append {a b : ℕ} (x x' : Fin a → Bool) (y y' : Fin b → Bool) :
    hammingDist (Fin.append x y) (Fin.append x' y') = hammingDist x x' + hammingDist y y' := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- The `(a + b)`-dimensional cube is the box product of the `a`-dimensional and the `b`-dimensional
cubes: a word is split into its first `a` and its last `b` positions. -/
def cubeProdIso (a b : ℕ) : (cube a).boxProd (cube b) ≃g cube (a + b) where
  toEquiv := Fin.appendEquiv a b
  map_rel_iff' := by
    rintro ⟨x, y⟩ ⟨x', y'⟩
    change hammingDist (Fin.append x y) (Fin.append x' y') = 1 ↔
      hammingDist x x' = 1 ∧ y = y' ∨ hammingDist y y' = 1 ∧ x = x'
    rw [hammingDist_append, ← hammingDist_eq_zero (x := y), ← hammingDist_eq_zero (x := x)]
    omega

end Peleg1989
