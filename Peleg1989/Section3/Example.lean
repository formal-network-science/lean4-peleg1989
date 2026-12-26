module

public import Peleg1989.Section3.FiveSpanner

/-! # Section 3: the Example, Figures 6, 7 and 8

The vertices and the maximal cliques are numbered from 0: the vertex `i` is the vertex `i + 1` of the
paper, and `figure6Clique i` is its maximal clique `K_{i+1}`. -/

@[expose] public section

namespace Peleg1989

/-- The graph of Figure 6. -/
def figure6 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(1, 4), s(3, 4), s(0, 5),
    s(5, 6), s(5, 7), s(6, 7)}

/-- The maximal cliques of the Example: `K_1 = {1, 2, 3}`, `K_2 = {2, 3, 4}`, `K_3 = {2, 4, 5}`,
`K_4 = {1, 6}` and `K_5 = {6, 7, 8}`. -/
def figure6Clique : Fin 5 → Set (Fin 8) :=
  ![{0, 1, 2}, {1, 2, 3}, {1, 3, 4}, {0, 5}, {5, 6, 7}]

/-- The arcs of the tree of Figure 7, oriented away from the root `K_1`. -/
def figure7Arcs : Set (Fin 5 × Fin 5) := {(0, 1), (1, 2), (0, 3), (3, 4)}

/-- The labeled arcs of the multigraph `H` of Figure 8: the triples of the tail, the head and the
label. -/
def figure8Arcs : Set (Fin 5 × Fin 5 × Fin 8) :=
  {(0, 1, 1), (0, 1, 2), (0, 2, 1), (1, 2, 1), (1, 2, 3), (0, 3, 0), (3, 4, 5)}

/-- **The Example** (`ex:6`). The graph of Figure 6 is chordal, connected, and its maximal cliques are
`K_1, …, K_5`. -/
theorem figure6_spec : figure6.Connected ∧ IsChordal figure6 ∧
    Function.Injective figure6Clique ∧
      ∀ K, Maximal figure6.IsClique K ↔ ∃ i, K = figure6Clique i := by
  sorry

/-- **The Example** (`ex:6`), Figures 7 and 8. The tree of Figure 7 is a clique tree as in Theorem 3.8,
rooted at `K_1`, and Figure 8 depicts its multigraph `H`. -/
theorem figure7_spec : ∃ T : RootedCliqueTree figure6, T.root.1 = figure6Clique 0 ∧
    (∀ K₁ K₂, T.tree.Adj K₁ K₂ ↔ ∃ i j, K₁.1 = figure6Clique i ∧ K₂.1 = figure6Clique j ∧
      ((i, j) ∈ figure7Arcs ∨ (j, i) ∈ figure7Arcs)) ∧
    ∀ v K₁ K₂, T.Arc v K₁ K₂ ↔ ∃ i j, K₁.1 = figure6Clique i ∧ K₂.1 = figure6Clique j ∧
      (i, j, v) ∈ figure8Arcs := by
  sorry

/-- **Section 3, after Lemma 3.9** (`text:3-share`). The other direction of Lemma 3.9 does not
necessarily hold: two maximal cliques that share a vertex need not be adjacent. In the Example, `K_1`
and `K_3` share the vertex 2. -/
theorem share_vertex_not_adj : ∃ (T : SimpleGraph (MaxClique figure6)) (K₁ K₂ : MaxClique figure6),
    IsCliqueTree figure6 T ∧ K₁ ≠ K₂ ∧ (K₁.1 ∩ K₂.1).Nonempty ∧ ¬ T.Adj K₁ K₂ := by
  sorry

/-- **Section 3, before Lemma 3.16** (`text:3-overlap`). The sets `E_3` and `E_4` are not disjoint, so
some edges play both roles. In the Example, the edge `(1, 2)` is in both. -/
theorem edges_overlap : ∃ T : RootedCliqueTree figure6, (T.edges₃ ∩ T.edges₄).Nonempty := by
  sorry

end Peleg1989
