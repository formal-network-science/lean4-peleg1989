module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Peleg1989.External.Gilbert1984.Separator
public import Peleg1989.Section3.StarSpanner

/-! # Section 3: the 3-spanner of a chordal graph

Theorem 3.4, the recursive partition of a chordal graph into separating cliques, Lemmas 3.5 and 3.6
and Theorem 3.7. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- **Theorem 3.4** (`thm:3.4`). Every `n`-vertex chordal graph `G` contains a maximal clique `C`
such that if the vertices in `C` are deleted from `G`, every connected component in the graph induced
by any remaining vertices is of size at most `n / 2`. -/
theorem theorem3_4 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ C : MaxClique G, ∀ c : (G.induce (C.1)ᶜ).ConnectedComponent,
      2 * c.supp.ncard ≤ Nat.card V :=
  External.Gilbert1984.exists_separating_clique hG

/-- `C` is a separating clique, as prescribed in Theorem 3.4, of the subgraph of `G` induced by `W`:
a maximal clique of it such that every connected component of the graph induced by `W \ C` has at
most `|W| / 2` vertices. -/
def IsSeparatingClique (G : SimpleGraph V) (W C : Set V) : Prop :=
  C ⊆ W ∧ Maximal (G.induce W).IsClique {x : W | x.1 ∈ C} ∧
    ∀ c : (G.induce (W \ C)).ConnectedComponent, 2 * c.supp.ncard ≤ W.ncard

/-- The choices of the construction: a separating clique `sep W` for each set `W` of vertices that
the algorithm meets, a vertex `center W` of it for the star spanner, and for each vertex `v` with a
neighbor in `sep W` one such neighbor `gate v W`, the `w_{hr}` of the paper. -/
structure Separation (G : SimpleGraph V) where
  /-- The separating clique `C_{ij}` of the graph `G_{ij}` induced by `W`. -/
  sep : Set V → Set V
  /-- The center of the star on the separating clique of `W`. -/
  center : Set V → V
  /-- A neighbor of `v` in the separating clique of `W`. -/
  gate : V → Set V → V
  isSeparatingClique : ∀ W, W.Nonempty → IsSeparatingClique G W (sep W)
  center_mem : ∀ W, W.Nonempty → center W ∈ sep W
  gate_mem : ∀ v W, (∃ w ∈ sep W, G.Adj v w) → gate v W ∈ sep W ∧ G.Adj v (gate v W)

namespace Separation

variable {G : SimpleGraph V} (S : Separation G)

/-- The collection `𝒢_i` of the algorithm, as sets of vertices, for `i = 1, 2, …` (and `level 0` is
`𝒢_1`): `𝒢_1 = {G}`, and `𝒢_{i+1}` contains the connected components of `G_{ij} \ C_{ij}` for each
`G_{ij} ∈ 𝒢_i`. -/
def level : ℕ → Set (Set V)
  | 0 => {Set.univ}
  | i + 1 => {W' | ∃ W ∈ level i, W.Nonempty ∧
      ∃ c : (G.induce (W \ S.sep W)).ConnectedComponent, W' = Subtype.val '' c.supp}

/-- The set `P` of the ordered pairs `(v, C_{hr})` such that `v` is a vertex in some clique `C_{ij}`
with `i > h` and `v` has a neighbor in the clique `C_{hr}`; the clique `C_{hr}` is given by its level
`h` and the set of vertices of `G_{hr}`. -/
def pairs : Set (V × ℕ × Set V) :=
  {x | x.2.2 ∈ S.level x.2.1 ∧ x.2.2.Nonempty ∧ (∃ i > x.2.1, ∃ W ∈ S.level i, x.1 ∈ S.sep W) ∧
    ∃ w ∈ S.sep x.2.2, G.Adj x.1 w}

/-- The edges `E_1`: a star on each separating clique. -/
def edges₁ : Set (Sym2 V) :=
  {e | ∃ i, ∃ W ∈ S.level i, W.Nonempty ∧ ∃ u ∈ S.sep W, u ≠ S.center W ∧ e = s(S.center W, u)}

/-- The edges `E_2`: one edge `(v, w_{hr})` for each element `(v, C_{hr})` of `P`. -/
def edges₂ : Set (Sym2 V) := {e | ∃ x ∈ S.pairs, e = s(x.1, S.gate x.1 x.2.2)}

/-- The spanner `G' = (V, E_1 ∪ E_2)`. -/
def spanner : SimpleGraph V := SimpleGraph.fromEdgeSet (S.edges₁ ∪ S.edges₂)

/-- Each vertex occurs in exactly one of the separating cliques. -/
theorem existsUnique_mem_sep [Finite V] (v : V) :
    ∃! x : ℕ × Set V, x.2 ∈ S.level x.1 ∧ v ∈ S.sep x.2 := by
  sorry

/-- Any graph `G_{ij} ∈ 𝒢_i` has at most `n / 2^{i-1}` vertices. -/
theorem ncard_mul_le [Finite V] {i : ℕ} {W : Set V} (hW : W ∈ S.level i) :
    W.ncard * 2 ^ i ≤ Nat.card V := by
  sorry

/-- For any `h < i` there is exactly one graph in `𝒢_h` that contains the graph `G_{ij}`, and none of
the other graphs in `𝒢_h` are even adjacent to `G_{ij}`. -/
theorem existsUnique_level {h i : ℕ} (hi : h < i) {W : Set V} (hW : W ∈ S.level i) :
    ∃ W₀ ∈ S.level h, W ⊆ W₀ ∧
      ∀ W₁ ∈ S.level h, (∃ u ∈ W, ∃ w ∈ W₁, u = w ∨ G.Adj u w) → W₁ = W₀ := by
  sorry

/-- **Lemma 3.5** (`lem:3.5`). The graph `G' = (V, E_1 ∪ E_2)` has `O(n log n)` edges: `|E_1| < n`,
`|P| ≤ n log₂ n`, and each member of `E_2` corresponds to a member of `P`. -/
theorem lemma3_5 [Finite V] [Nonempty V] :
    S.edges₁.ncard < Nat.card V ∧
      (S.pairs.ncard : ℝ) ≤ Nat.card V * Real.logb 2 (Nat.card V) ∧
        (S.spanner.edgeSet.ncard : ℝ) ≤
          Nat.card V + Nat.card V * Real.logb 2 (Nat.card V) := by
  sorry

/-- **Lemma 3.6** (`lem:3.6`). The graph `G' = (V, E_1 ∪ E_2)` is a 3-spanner for `G`. -/
theorem lemma3_6 [Finite V] : IsSpanner G S.spanner 3 := by
  sorry

end Separation

/-- The algorithm can make its choices on a chordal graph, by Theorem 3.4 applied to its induced
subgraphs. -/
theorem exists_separation [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsChordal G) :
    Nonempty (Separation G) := by
  sorry

/-- **Theorem 3.7** (`thm:3.7`). For every `n`-vertex chordal graph `G = (V, E)` there is a 3-spanner
`G' = (V, E')` with `O(n log n)` edges. -/
theorem theorem3_7 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 3 ∧ (G'.edgeSet.ncard : ℝ) ≤
      Nat.card V + Nat.card V * Real.logb 2 (Nat.card V) := by
  sorry

end Peleg1989
