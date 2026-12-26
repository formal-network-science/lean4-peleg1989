module

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Classes.NP
public import Peleg1989.Defs

/-! # Polynomial time: the definitions of the Challenge and those of the library

The definitions of `Peleg1989.Defs` agree with those of the CSLib frontier library, which has the
tools that prove functions computable in polynomial time and problems NP-complete: polynomial time,
NP, NP-completeness, and the graph of a list of vertices and a list of edges. -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding Turing.MultiTapeTM

theorem polyTime_iff {α β : Type} {f : α → β} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} :
    PolyTime f encIn encOut ↔ ComputableInPolyTime f encIn encOut :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_bounds⟩

theorem np_eq {α : Type} (enc : α ↪ List Bool) : NP enc = Cslib.Complexity.NP enc := by
  ext A
  simp only [NP, Cslib.Complexity.NP, Cslib.Complexity.IsVerifier, Set.mem_ofPred_eq, polyTime_iff]
  rfl

theorem npComplete_iff {β : Type} (encB : β ↪ List Bool) (B : Set β) :
    NPComplete encB B ↔ B ∈ NP encB ∧ Cslib.Complexity.NPHard encB B := by
  simp only [NPComplete, Cslib.Complexity.NPHard, Cslib.Complexity.PolyTimeHard,
    Cslib.Complexity.HardUnder, np_eq, PolyTimeReducible, Cslib.Complexity.PolyTimeReducible,
    polyTime_iff]

/-- The graph of `Peleg1989.Defs` is that of the library. -/
theorem graph_eq (x : GraphData) : graph x = (⟨x.1, x.2⟩ : Cslib.Complexity.Graph).induced := by
  ext u v
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj, graph,
    SimpleGraph.fromRel_adj, Ne, Subtype.ext_iff]

theorem graph_adj {x : GraphData} {u v : {v // v ∈ x.1}} :
    (graph x).Adj u v ↔ u.val ≠ v.val ∧ ((u.val, v.val) ∈ x.2 ∨ (v.val, u.val) ∈ x.2) := by
  rw [graph, SimpleGraph.fromRel_adj, Ne, Subtype.ext_iff]

end Peleg1989
