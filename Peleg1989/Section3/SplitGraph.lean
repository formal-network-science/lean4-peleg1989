module

public import Mathlib.Combinatorics.Configuration
public import Peleg1989.Section3.StarSpanner

/-! # Section 3: split graphs whose 2-spanners have many edges

Lemma 3.3, with Figures 4 and 5. -/

@[expose] public section

namespace Peleg1989

/-- The split graph of an incidence relation: the points `x ∈ X` form a clique, the elements of `Y`
form an independent set, and `y_i ∈ Y` is connected to all the points `x ∈ L_i`. -/
def splitGraph {X Y : Type*} (L : Y → Set X) : SimpleGraph (X ⊕ Y) :=
  SimpleGraph.fromRel fun
    | .inl _, .inl _ => True
    | .inl x, .inr y => x ∈ L y
    | _, _ => False

/-- The "crossing" edges `E_c` of the split graph: the edges `(x, y)` with `x ∈ X` and `y ∈ Y`. -/
def crossingEdges {X Y : Type*} (L : Y → Set X) : Set (X × Y) := {e | e.1 ∈ L e.2}

theorem isSplit_splitGraph {X Y : Type*} (L : Y → Set X) : IsSplit (splitGraph L) := by
  sorry

/-- The claim in the proof of Lemma 3.3: when two different lines have at most one common point, a
2-spanner of the split graph contains a distinct edge for each crossing edge. -/
theorem ncard_crossingEdges_le {X Y : Type*} [Finite X] [Finite Y] {L : Y → Set X}
    (hL : ∀ i j, i ≠ j → (L i ∩ L j).Subsingleton) {G' : SimpleGraph (X ⊕ Y)}
    (h : IsSpanner (splitGraph L) G' 2) :
    (crossingEdges L).ncard ≤ G'.edgeSet.ncard := by
  sorry

/-- The construction of the proof of Lemma 3.3: for any prime `q` there is a split graph with
`n = 2 (q² + q + 1)` vertices, from a projective plane of order `q`, for which every 2-spanner
requires `|E_c| = q³ + 2q² + 2q + 1` edges. -/
theorem exists_splitGraph_of_prime {q : ℕ} (hq : q.Prime) :
    ∃ G : SimpleGraph (Fin (2 * (q ^ 2 + q + 1))), G.Connected ∧ IsSplit G ∧
      ∀ G', IsSpanner G G' 2 → q ^ 3 + 2 * q ^ 2 + 2 * q + 1 ≤ G'.edgeSet.ncard := by
  sorry

/-- **Lemma 3.3** (`lem:3.3`). There exist infinitely many `n`-vertex chordal graphs `G = (V, E)` for
which every 2-spanner requires `Ω(n^{1.5})` edges. They are split graphs, and there is one, connected,
for every large `n`. -/
theorem lemma3_3 : ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ IsSplit G ∧ IsChordal G ∧
      ∀ G', IsSpanner G G' 2 → c * (n : ℝ) ^ (1.5 : ℝ) ≤ G'.edgeSet.ncard := by
  sorry

/-! ### Figures 4 and 5 -/

/-- The lines of Figure 4, the case `q = 1`: three points, and three lines `L_1 = {x_1, x_2}`,
`L_2 = {x_1, x_3}`, `L_3 = {x_2, x_3}`, with the indices from 0. -/
def figure4Lines : Fin 3 → Set (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]

/-- The graph of Figure 5: the edges `x_1 y_1`, `x_2 y_3`, `x_3 y_2`, `x_3 y_3`, `x_1 x_2`,
`x_1 x_3`. -/
def figure5 : SimpleGraph (Fin 3 ⊕ Fin 3) :=
  SimpleGraph.fromEdgeSet {s(.inl 0, .inr 0), s(.inl 1, .inr 2), s(.inl 2, .inr 1),
    s(.inl 2, .inr 2), s(.inl 0, .inl 1), s(.inl 0, .inl 2)}

/-- **Figures 4 and 5** (`fig:5`). The graph of Figure 5 is a 2-spanner of the split graph of
Figure 4, with as many edges as there are crossing edges, 6: the least number. -/
theorem figure5_isSpanner : IsSpanner (splitGraph figure4Lines) figure5 2 ∧
    figure5.edgeSet.ncard = 6 ∧ (crossingEdges figure4Lines).ncard = 6 := by
  sorry

end Peleg1989
