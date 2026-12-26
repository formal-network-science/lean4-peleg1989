module

public import Peleg1989.External.GareyJohnson1979.EdgeDominatingSet
public import Peleg1989.Section2.Spanner

/-! # Section 2: the reduction of Theorem 2.2

The graph `G(H)` of a bipartite graph `H = (X, Y, A)`, its normal subset `N`, and the
correspondence between the normal solutions of the 2-spanner problem on `G(H)` and the edge
dominating sets of `H`, with Figures 1, 2 and 3. -/

@[expose] public section

namespace Peleg1989

open External.GareyJohnson1979

section Reduction

variable {X Y : Type*} [LinearOrder X] [LinearOrder Y]

/-- The vertices of `G(H)`: `X`, `Y`, a vertex `x_{ij}` for every pair `x_i, x_j` of vertices of `X`
with `i < j`, and similarly for the vertices in `Y`. -/
inductive Vertex (X Y : Type*) [LT X] [LT Y]
  | x (i : X)
  | y (i : Y)
  | xx (i j : X) (h : i < j)
  | yy (i j : Y) (h : i < j)

/-- The normal subset `N` of `E_{xy}`: the edges `(x_i, x_j)` and `(x_i, x_{ij})` for `i < j`, and
similarly for `Y`. -/
def normalSet (X Y : Type*) [LT X] [LT Y] : Set (Sym2 (Vertex X Y)) :=
  {e | (∃ i j : X, ∃ h : i < j, e = s(.x i, .x j) ∨ e = s(.x i, .xx i j h)) ∨
    ∃ i j : Y, ∃ h : i < j, e = s(.y i, .y j) ∨ e = s(.y i, .yy i j h)}

/-- The edges `E_{xy}` of `G(H)` that do not come from `H`: the edges `(x_i, x_j)`, `(x_i, x_{ij})`
and `(x_j, x_{ij})` for `i < j`, and similarly for `Y`. -/
def triangleSet (X Y : Type*) [LT X] [LT Y] : Set (Sym2 (Vertex X Y)) :=
  normalSet X Y ∪ {e | (∃ i j : X, ∃ h : i < j, e = s(.x j, .xx i j h)) ∨
    ∃ i j : Y, ∃ h : i < j, e = s(.y j, .yy i j h)}

/-- The edges of `G(H)` that come from a set `A` of edges of `H`. -/
def crossSet (A : Set (X × Y)) : Set (Sym2 (Vertex X Y)) :=
  (fun e : X × Y => s(Vertex.x e.1, Vertex.y e.2)) '' A

/-- The graph `G(H) = (V, E)`, with `E = A ∪ E_{xy}`. -/
def reductionGraph (A : Set (X × Y)) : SimpleGraph (Vertex X Y) :=
  SimpleGraph.fromEdgeSet (crossSet A ∪ triangleSet X Y)

/-- The subgraph of `G(H)` with the edges `N ∪ A'`: the normal solutions of the 2-spanner problem
are those of this form. -/
def normalGraph (A' : Set (X × Y)) : SimpleGraph (Vertex X Y) :=
  SimpleGraph.fromEdgeSet (crossSet A' ∪ normalSet X Y)

/-- `|N| = n_x (n_x - 1) + n_y (n_y - 1)`, and the edges of `A'` are not in `N`. -/
theorem ncard_edgeSet_normalGraph [Finite X] [Finite Y] (A' : Set (X × Y)) :
    (normalGraph A').edgeSet.ncard = A'.ncard + Nat.card X * (Nat.card X - 1) +
      Nat.card Y * (Nat.card Y - 1) := by
  sorry

/-- A set `E'` of edges is a 2-spanner of `G` iff for every edge `(u, v) ∈ E \ E'` there is a vertex
`w` such that `(u, w), (w, v) ∈ E'`. -/
theorem isSpanner_two_iff {V : Type*} {G G' : SimpleGraph V} (hG : G' ≤ G) :
    IsSpanner G G' 2 ↔ ∀ u v, G.Adj u v → ¬ G'.Adj u v → ∃ w, G'.Adj u w ∧ G'.Adj w v := by
  sorry

/-- If `E'' = B ∪ A'`, `B ⊆ E_{xy}`, `A' ⊆ A` is a solution for `G(H)`, then `E' = N ∪ A'` is a
normal solution for `G(H)` and `|N| ≤ |B|`. -/
theorem isSpanner_normalGraph_of_solution [Finite X] [Finite Y] {A A' : Set (X × Y)} (hA : A' ⊆ A)
    {B : Set (Sym2 (Vertex X Y))} (hB : B ⊆ triangleSet X Y)
    (h : IsSpanner (reductionGraph A) (SimpleGraph.fromEdgeSet (crossSet A' ∪ B)) 2) :
    IsSpanner (reductionGraph A) (normalGraph A') 2 ∧ (normalSet X Y).ncard ≤ B.ncard := by
  sorry

/-- `E' = N ∪ A'`, `A' ⊆ A`, is a normal solution for `G(H)` iff `A'` is an edge dominating set for
`H`. -/
theorem isSpanner_normalGraph_iff {A A' : Set (X × Y)} (hA : A' ⊆ A) :
    IsSpanner (reductionGraph A) (normalGraph A') 2 ↔ IsEdgeDominating A A' := by
  sorry

/-- The reduction: `H` has an edge dominating set of size at most `K` iff `G(H)` has a 2-spanner
with at most `m = K + n_x (n_x - 1) + n_y (n_y - 1)` edges. -/
theorem exists_isSpanner_reductionGraph_iff [Finite X] [Finite Y] (A : Set (X × Y)) (K : ℕ) :
    (∃ G', IsSpanner (reductionGraph A) G' 2 ∧ G'.edgeSet.ncard ≤
      K + Nat.card X * (Nat.card X - 1) + Nat.card Y * (Nat.card Y - 1)) ↔
    ∃ A', IsEdgeDominating A A' ∧ A'.ncard ≤ K := by
  sorry

/-- `G(H)` is connected when `H` has an edge. -/
theorem connected_reductionGraph {A : Set (X × Y)} (hA : A.Nonempty) :
    (reductionGraph A).Connected := by
  sorry

end Reduction

/-! ### Figures 1, 2 and 3 -/

/-- The graph `H` of Figure 1: the edges `x_1 y_1`, `x_1 y_2`, `x_2 y_1`, `x_3 y_2`, with the indices
from 0. -/
def figure1 : Set (Fin 3 × Fin 2) := {(0, 0), (0, 1), (1, 0), (2, 1)}

/-- The edges `A'` of `H` in the normal 2-spanner of Figure 3: `x_2 y_1` and `x_3 y_2`. -/
def figure3 : Set (Fin 3 × Fin 2) := {(1, 0), (2, 1)}

/-- **Figure 2** (`fig:2`). For the graph of Figure 1, `E_{xy}` has 12 edges, 8 of them in `N`. -/
theorem figure2_ncard : (triangleSet (Fin 3) (Fin 2)).ncard = 12 ∧
    (normalSet (Fin 3) (Fin 2)).ncard = 8 := by
  sorry

/-- **Figure 3** (`fig:3`). `A'` is an edge dominating set of the graph of Figure 1, and `N ∪ A'` is
a normal 2-spanner, with 10 edges. -/
theorem figure3_isSpanner : IsEdgeDominating figure1 figure3 ∧
    IsSpanner (reductionGraph figure1) (normalGraph figure3) 2 ∧
      (normalGraph figure3).edgeSet.ncard = 10 := by
  sorry

end Peleg1989
