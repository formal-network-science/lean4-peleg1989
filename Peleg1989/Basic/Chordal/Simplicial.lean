module

public import Peleg1989.Basic.Chordal.Defs

/-! # Simplicial vertices of chordal graphs -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- A vertex is simplicial if its neighbors induce a clique. -/
def IsSimplicial (G : SimpleGraph V) (v : V) : Prop := G.IsClique (G.neighborSet v)

/-- **Dirac's theorem**. Every chordal graph with at least one vertex has a simplicial vertex. -/
theorem exists_isSimplicial [Finite V] [Nonempty V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ v, IsSimplicial G v := by
  sorry

/-- An induced subgraph of a chordal graph is chordal. -/
theorem isChordal_induce {G : SimpleGraph V} (hG : IsChordal G) (s : Set V) :
    IsChordal (G.induce s) := by
  sorry

/-- A graph is chordal when it has a simplicial vertex whose removal leaves a chordal graph. -/
theorem isChordal_of_isSimplicial {G : SimpleGraph V} {v : V} (hv : IsSimplicial G v)
    (hG : IsChordal (G.induce {v}ᶜ)) : IsChordal G := by
  sorry

end Peleg1989
