module

public import Peleg1989.Section2.Spanner

/-! # Peleg and Ullman 1987: sparse 3-spanners of the hypercubes -/

@[expose] public section

namespace External.PelegUllman1987

open Peleg1989

/-- **Lemma 2.10** (`lem:2.10`), from Peleg and Ullman (1987). For every `d ≥ 0` the
`d`-dimensional cube has a 3-spanner with fewer than `7 · 2^d` edges. -/
theorem exists_spanner_cube (d : ℕ) :
    ∃ G', IsSpanner (cube d) G' 3 ∧ G'.edgeSet.ncard < 7 * 2 ^ d := by
  sorry

end External.PelegUllman1987
