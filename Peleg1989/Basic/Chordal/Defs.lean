module

public import Peleg1989.Defs

/-! # Maximal cliques and clique trees

A clique tree of a graph `G` is a tree whose nodes are the maximal cliques of `G`, such that the
maximal cliques that contain a given vertex induce a subtree. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- The collection `𝒦(G)` of the maximal cliques of `G`. -/
abbrev MaxClique (G : SimpleGraph V) : Type _ := {K : Set V // Maximal G.IsClique K}

/-- `T` is a clique tree of `G`: an unrooted, undirected tree over the vertex set `𝒦(G)` such that
for any vertex `v ∈ V` the set of maximal cliques containing `v` induces a subtree of `T` (and not
just a subforest). -/
structure IsCliqueTree (G : SimpleGraph V) (T : SimpleGraph (MaxClique G)) : Prop where
  isTree : T.IsTree
  subtree : ∀ v, (T.induce {K | v ∈ K.1}).IsTree

end Peleg1989
