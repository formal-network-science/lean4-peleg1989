module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Chordal
public import Peleg1989.Basic.Chordal.Cycle

/-! # Chordal graphs: the definition of the Challenge and that of CSLib Frontier -/

@[expose] public section

namespace Peleg1989

/-- The chordal graphs of `Peleg1989.Defs`, by induced cycles, are those of CSLib Frontier, by
closed walks without a chord. -/
theorem isChordal_iff_isChordal {V : Type*} {G : SimpleGraph V} : IsChordal G ↔ G.IsChordal :=
  isChordal_iff_forall_not_isChordless

end Peleg1989
