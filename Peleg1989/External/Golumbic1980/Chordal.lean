module

public import Peleg1989.Basic.Chordal.Defs

/-! # Golumbic 1980: two facts on chordal graphs -/

@[expose] public section

namespace External.Golumbic1980

open Peleg1989

variable {V : Type*}

/-- **Split graphs are chordal** (`ext:split`), Golumbic (*Algorithmic Graph Theory and Perfect
Graphs*, 1980). -/
theorem isChordal_of_isSplit {G : SimpleGraph V} (hG : IsSplit G) : IsChordal G := by
  sorry

/-- **The number of maximal cliques** (`ext:max-cliques`), Golumbic (1980). A chordal graph with
`n ≥ 1` vertices has at most `n` maximal cliques. -/
theorem card_maxClique_le [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsChordal G) :
    Nat.card (MaxClique G) ≤ Nat.card V := by
  sorry

end External.Golumbic1980
