module

public import Peleg1989.Basic.Chordal.Defs

/-! # Buneman 1974 and Gavril 1974: chordal graphs are the graphs with a clique tree -/

@[expose] public section

namespace External.Gavril1974

open Peleg1989

/-- **Theorem 3.8** (`thm:3.8`), from Buneman (1974) and Gavril (1974). `G = (V, E)` is a chordal
graph if and only if there exists an unrooted, undirected tree `T` over the vertex set `𝒦(G)` such
that for any vertex `v ∈ V` the set of maximal cliques containing `v` induces a subtree of `T`. -/
theorem isChordal_iff_exists_isCliqueTree {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsChordal G ↔ ∃ T, IsCliqueTree G T := by
  sorry

/-- **Theorem 3.8** (`thm:3.8`), second part. The subtrees corresponding to distinct vertices
`v, w ∈ V` intersect if and only if `v` and `w` are adjacent. -/
theorem exists_mem_maxClique_iff {V : Type*} [Finite V] (G : SimpleGraph V) {v w : V}
    (hvw : v ≠ w) : (∃ K : MaxClique G, v ∈ K.1 ∧ w ∈ K.1) ↔ G.Adj v w := by
  sorry

end External.Gavril1974
