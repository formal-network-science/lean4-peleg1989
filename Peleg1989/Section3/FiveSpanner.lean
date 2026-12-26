module

public import Peleg1989.Section3.CliqueTree

/-! # Section 3: the 5-spanner of a chordal graph

The edge sets `E_3` and `E_4`, Lemmas 3.16 and 3.17 and Theorem 3.18. `Peleg1989.Section3.Algorithm`
constructs the spanner in polynomial time. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

namespace RootedCliqueTree

variable (T : RootedCliqueTree G)

/-- The edges `E_3`: for every vertex `w ≠ v_R`, the edge `(w, v_{C(w)})`. -/
def edges₃ : Set (Sym2 V) :=
  {e | ∃ w K v, ¬ T.IsLeader T.root w ∧ T.IsShallowest w K ∧ T.IsLeader K v ∧ e = s(w, v)}

/-- The edges `E_4`: for every maximal clique `K` such that `v_K ≠ v_R`, the edge
`(v_{s(K)}, v_K)`. -/
def edges₄ : Set (Sym2 V) :=
  {e | ∃ K S u v, T.IsLeader K v ∧ ¬ T.IsLeader T.root v ∧ T.IsSupplier K S ∧ T.IsLeader S u ∧
    e = s(u, v)}

/-- The graph `G' = (V, E_3 ∪ E_4)`. -/
def fiveSpanner : SimpleGraph V := SimpleGraph.fromEdgeSet (T.edges₃ ∪ T.edges₄)

/-- **Section 3, the edges of `E_4`** (`text:3-e4`). It follows from Lemma 3.14 that the edges of
`E_4` exist in the graph `G`; so do those of `E_3`, and no pair of these sets is a loop. -/
theorem edges_subset [Finite V] (hc : G.Connected) : T.edges₃ ∪ T.edges₄ ⊆ G.edgeSet := by
  sorry

/-- **Lemma 3.16** (`lem:3.16`). The graph `G' = (V, E_3 ∪ E_4)`, which is a subgraph of `G`, has at
most `2n - 2` edges: `|E_3| ≤ n - 1` and `|E_4| ≤ n - 1`. -/
theorem lemma3_16 [Finite V] (hc : G.Connected) (hG : IsChordal G) :
    T.fiveSpanner ≤ G ∧ T.edges₃.ncard ≤ Nat.card V - 1 ∧ T.edges₄.ncard ≤ Nat.card V - 1 ∧
      T.fiveSpanner.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  sorry

/-- **Lemma 3.17** (`lem:3.17`). The graph `G' = (V, E_3 ∪ E_4)` is a 5-spanner for `G`. -/
theorem lemma3_17 [Finite V] (hc : G.Connected) : IsSpanner G T.fiveSpanner 5 := by
  sorry

end RootedCliqueTree

omit [LinearOrder V] in
/-- **Theorem 3.18** (`thm:3.18`). Every `n`-vertex chordal graph `G = (V, E)` has a 5-spanner
`G' = (V, E')` with `O(n)` edges, at most `2n - 2`. If `G` is not connected, each component is
considered separately. -/
theorem theorem3_18 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 5 ∧ G'.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  sorry

end Peleg1989
