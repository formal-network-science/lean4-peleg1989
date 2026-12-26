module

public import Peleg1989.Defs

/-! # Garey and Johnson 1979, problem GT2: edge dominating sets of bipartite graphs -/

@[expose] public section

namespace External.GareyJohnson1979

open Cslib Cslib.Encoding Peleg1989

/-- The data of a bipartite graph `H = (X, Y, A)`: the list of the vertices of `X`, the list of the
vertices of `Y`, and the list of the edges, each a pair of a vertex of `X` and a vertex of `Y`. The
two sides are disjoint by convention: a number may name a vertex of each. -/
abbrev BipartiteData : Type := (List ℕ × List ℕ) × List (ℕ × ℕ)

/-- The edges of the bipartite graph: the listed pairs of a listed vertex of `X` and a listed vertex
of `Y`. -/
def edges (H : BipartiteData) : Set (ℕ × ℕ) :=
  {e | e ∈ H.2 ∧ e.1 ∈ H.1.1 ∧ e.2 ∈ H.1.2}

/-- `A'` is an edge dominating set of the bipartite graph with the edges `A`: a subset of `A` such
that every edge in `A \ A'` is adjacent to an edge in `A'`. Edges are pairs of a vertex of `X` and a
vertex of `Y`, and two of them are adjacent when they share an endpoint. -/
def IsEdgeDominating {X Y : Type*} (A A' : Set (X × Y)) : Prop :=
  A' ⊆ A ∧ ∀ e ∈ A \ A', ∃ f ∈ A', f.1 = e.1 ∨ f.2 = e.2

/-- An instance is encoded as the lists of the two sides, the list of the edges and the bound, in
binary. -/
def encBipartite : BipartiteData × ℕ ↪ List Bool :=
  encProd (encProd (encProd (encList encNat) (encList encNat)) encEdges) encNat

/-- **Edge Dominating Set** for bipartite graphs: whether `H` has an edge dominating set of size at
most `K`, for an integer `K ≥ 1`. -/
def EdgeDominatingSet : Set (BipartiteData × ℕ) :=
  {x | 1 ≤ x.2 ∧ ∃ A', IsEdgeDominating (edges x.1) A' ∧ A'.ncard ≤ x.2}

/-- **Problem GT2** (`ext:gt2`) of Garey and Johnson (1979), for bipartite graphs: Edge Dominating
Set is NP-complete. -/
theorem edgeDominatingSet_npComplete : NPComplete encBipartite EdgeDominatingSet := by
  sorry

end External.GareyJohnson1979
