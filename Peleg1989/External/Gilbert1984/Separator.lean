module

public import Peleg1989.Basic.Chordal.Defs

/-! # Gilbert, Rose and Edenbrandt 1984: separating cliques of chordal graphs -/

@[expose] public section

namespace External.Gilbert1984

open Peleg1989

/-- **Theorem 3.4** (`thm:3.4`), from Gilbert, Rose and Edenbrandt (1984). Every `n`-vertex chordal
graph `G` contains a maximal clique `C` such that if the vertices in `C` are deleted from `G`, every
connected component in the graph induced by any remaining vertices is of size at most `n / 2`. -/
theorem exists_separating_clique {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ C : MaxClique G, ∀ c : (G.induce (C.1)ᶜ).ConnectedComponent,
      2 * c.supp.ncard ≤ Nat.card V := by
  sorry

end External.Gilbert1984
