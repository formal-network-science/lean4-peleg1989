module

public import Peleg1989.External.Golumbic1980.Chordal
public import Peleg1989.Section2.Spanner

/-! # Section 3: facts on chordal graphs, star spanners and 2-spanners -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- **Section 3, split graphs** (`text:3-split`). Every split graph is chordal. -/
theorem isChordal_of_isSplit {G : SimpleGraph V} (hG : IsSplit G) : IsChordal G :=
  External.Golumbic1980.isChordal_of_isSplit hG

/-- **Section 3, the girth of chordal graphs** (`text:3-girth`). Every connected chordal graph is
either a tree or has girth 3. -/
theorem isTree_or_egirth_eq_three {G : SimpleGraph V} (hc : G.Connected) (hG : IsChordal G) :
    G.IsTree ∨ G.egirth = 3 := by
  sorry

/-- **Section 3, induced subgraphs** (`text:3-induced`). Any induced subgraph of a chordal graph is
also chordal. -/
theorem IsChordal.induce {G : SimpleGraph V} (hG : IsChordal G) (s : Set V) :
    IsChordal (G.induce s) := by
  sorry

/-- The star spanner of `G` that a selection of a vertex `v_K` in every maximal clique `K` of `G`
determines: its edges are those of `E' = ⋃ E_K`, with `E_K = {(v_K, u) | u ∈ K, u ≠ v_K}`. -/
def starSpanner (G : SimpleGraph V) (c : MaxClique G → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ K : MaxClique G, ∃ u ∈ K.1, u ≠ c K ∧ e = s(c K, u)}

/-- **Lemma 3.1** (`lem:3.1`). Every star spanner `G' = (V, E')` for `G` is a 2-spanner. -/
theorem lemma3_1 [Finite V] {G : SimpleGraph V} {c : MaxClique G → V} (hc : ∀ K, c K ∈ K.1) :
    IsSpanner G (starSpanner G c) 2 := by
  sorry

/-- The construction of the proof of Theorem 3.2: an `n`-vertex chordal graph has a star spanner
with at most `2 n^{1.5}` edges. -/
theorem exists_starSpanner_ncard_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : IsChordal G) : ∃ c : MaxClique G → V, (∀ K, c K ∈ K.1) ∧
      ((starSpanner G c).edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) ^ (1.5 : ℝ) := by
  sorry

/-- **Theorem 3.2** (`thm:3.2`). For every `n`-vertex chordal graph `G = (V, E)` there is a 2-spanner
`G' = (V, E')` with `O(n^{1.5})` edges. The constant of the `O` is 2. -/
theorem theorem3_2 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 2 ∧
      (G'.edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) ^ (1.5 : ℝ) := by
  sorry

end Peleg1989
