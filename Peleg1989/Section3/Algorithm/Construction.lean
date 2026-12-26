module

public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
public import CslibFrontier.Foundations.Data.List.CourseOfValues
public import Peleg1989.Basic.PolyTime

/-! # Section 3: the construction of the 5-spanner, on lists of natural numbers

The algorithm of Theorem 3.18, on the list `X` of the vertices and the list `E` of the edges of a
chordal graph. Each connected component is considered separately, with its vertices listed in `W`:

* `elimination E W`: a simplicial vertex of the remaining graph is removed again and again, which
  lists the vertices with the last removed one first;
* `cliqueTree E W`: the maximal cliques are built by adding the vertices in that order. The clique
  tree of Theorem 3.8 is a list of nodes: the node `i` holds the path of indices from the root `R`,
  which has the index 0, to the parent of the `i`-th maximal clique, and the vertices of this
  clique;
* `pathLengths L`: the lengths `p(K)` of the shortest paths from `R` to the maximal cliques in the
  multigraph `H`;
* `leader L P i`, `supplier L P i`, `shallowest L w`: the leaders `v_K`, the suppliers `s(K)` and
  the maximal cliques `C(w)`;
* `edges₃ L P W`, `edges₄ L P`: the edges `E_3` and `E_4`. -/

@[expose] public section

namespace Peleg1989.ListConstruction

open Cslib.Complexity

/-- The least number in a list, and 0 for the empty list. -/
def leastOf (l : List ℕ) : ℕ := (l.find? fun v => l.all fun u => decide (v ≤ u)).getD 0

/-- `u` and `v` are different and joined by an edge listed in `E`, in either direction. -/
def adjB (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u, v) ∈ E) || decide ((v, u) ∈ E))

/-- Every number in `A` is in `B`. -/
def subsetB (A B : List ℕ) : Bool := A.all fun a => decide (a ∈ B)

/-- Some number is in both `A` and `B`. -/
def meetsB (A B : List ℕ) : Bool := A.any fun a => decide (a ∈ B)

/-! ### Elimination -/

/-- `v` is a simplicial vertex of the graph with the vertices `S` and the edges `E`. -/
def simplicialB (E : List (ℕ × ℕ)) (S : List ℕ) (v : ℕ) : Bool :=
  S.all fun a => S.all fun b => !(adjB E v a && adjB E v b) || (decide (a = b) || adjB E a b)

/-- A step of the elimination: the first simplicial vertex of the graph on the remaining vertices
`st.1` moves to the front of the list `st.2` of the removed vertices. -/
def eliminationStep (E : List (ℕ × ℕ)) (st : List ℕ × List ℕ) : List ℕ × List ℕ :=
  (st.1.find? (simplicialB E st.1)).elim st fun v =>
    (st.1.filter fun u => decide (u ≠ v), v :: st.2)

/-- The vertices of `W` in the reverse of an order in which each vertex is simplicial in the graph
that is left when the vertices before it are removed. -/
def elimination (E : List (ℕ × ℕ)) (W : List ℕ) : List ℕ :=
  ((eliminationStep E)^[W.length] (W, [])).2

/-! ### The clique tree -/

/-- A node of a rooted clique tree: the indices of its proper ancestors, from the root on, and the
vertices of its maximal clique. -/
abbrev Node : Type := List ℕ × List ℕ

/-- The indices of the proper ancestors of the node `i`, from the root on. -/
def path (L : List Node) (i : ℕ) : List ℕ := (L.getD i ([], [])).1

/-- The maximal clique of the node `i`. -/
def clique (L : List Node) (i : ℕ) : List ℕ := (L.getD i ([], [])).2

/-- The first node whose clique contains `N`. -/
def host (N : List ℕ) (L : List Node) : ℕ :=
  ((List.range L.length).find? fun j => subsetB N (clique L j)).getD 0

/-- The clique tree when a vertex `v` with the neighbors `N` is added to the graph. If `N` is the
clique of a node, then `v` joins this clique. Otherwise there is a new maximal clique `N ∪ {v}`, and
its parent is a node whose clique contains `N`. -/
def insertVertex (N : List ℕ) (v : ℕ) (L : List Node) : List Node :=
  if L = [] then [([], v :: N)]
  else if subsetB (clique L (host N L)) N then
    L.set (host N L) (path L (host N L), v :: N)
  else L ++ [(path L (host N L) ++ [host N L], v :: N)]

/-- Add the vertex `v` to the graph on the vertices `st.1`, which has the clique tree `st.2`. -/
def treeStep (E : List (ℕ × ℕ)) (st : List ℕ × List Node) (v : ℕ) : List ℕ × List Node :=
  (v :: st.1, insertVertex (st.1.filter (adjB E v)) v st.2)

/-- A rooted clique tree of the chordal graph with the vertices `W` and the edges `E`. -/
def cliqueTree (E : List (ℕ × ℕ)) (W : List ℕ) : List Node :=
  ((elimination E W).foldl (treeStep E) ([], [])).2

/-! ### The multigraph `H`, the leaders and the suppliers -/

/-- The length `p(K)` of the node with the index `P.length`, from the list `P` of the lengths of the
nodes before it: 0 for the root, and otherwise one more than the least length of a proper ancestor
that has a vertex in common with `K`, which is the tail of an arc of `H` to `K`. -/
def pathLengthStep (L : List Node) (P : List ℕ) : ℕ :=
  if path L P.length = [] then 0
  else leastOf (((path L P.length).filter fun j =>
    meetsB (clique L j) (clique L P.length)).map fun j => P.getD j 0) + 1

/-- The list of the lengths `p(K)`. -/
def pathLengths (L : List Node) : List ℕ := List.courseOfValues (pathLengthStep L) L.length

/-- The tail of the arcs of `A_t(K)`, where `K` is the node `i`: the shallowest proper ancestor `J`
that has a vertex in common with `K` and satisfies `p(J) + 1 = p(K)`. -/
def tail (L : List Node) (P : List ℕ) (i : ℕ) : ℕ :=
  ((path L i).find? fun j =>
    meetsB (clique L j) (clique L i) && decide (P.getD j 0 + 1 = P.getD i 0)).getD 0

/-- The leader `v_K` of the node `i`. -/
def leader (L : List Node) (P : List ℕ) (i : ℕ) : ℕ :=
  if path L i = [] then leastOf (clique L i)
  else leastOf ((clique L i).filter fun v => decide (v ∈ clique L (tail L P i)))

/-- The supplier `s(K)` of the node `i`: the deepest ancestor `K'` with `p(K') < p(K)`, and the root
for the root. -/
def supplier (L : List Node) (P : List ℕ) (i : ℕ) : ℕ :=
  ((path L i).reverse.find? fun j => decide (P.getD j 0 < P.getD i 0)).getD 0

/-- The shallowest node `C(w)` whose clique contains `w`: it is the first one. -/
def shallowest (L : List Node) (w : ℕ) : ℕ :=
  ((List.range L.length).find? fun i => decide (w ∈ clique L i)).getD 0

/-- The edges `E_3`: `(w, v_{C(w)})` for every vertex `w ≠ v_R`. -/
def edges₃ (L : List Node) (P W : List ℕ) : List (ℕ × ℕ) :=
  (W.filter fun w => decide (w ≠ leader L P 0)).map fun w => (w, leader L P (shallowest L w))

/-- The edges `E_4`: `(v_{s(K)}, v_K)` for every maximal clique `K` with `v_K ≠ v_R`. -/
def edges₄ (L : List Node) (P : List ℕ) : List (ℕ × ℕ) :=
  ((List.range L.length).filter fun i => decide (leader L P i ≠ leader L P 0)).map fun i =>
    (leader L P (supplier L P i), leader L P i)

/-- The edges `E_3 ∪ E_4` of a connected chordal graph with a given clique tree. -/
def treeEdges (L : List Node) (W : List ℕ) : List (ℕ × ℕ) :=
  edges₃ L (pathLengths L) W ++ edges₄ L (pathLengths L)

/-! ### The components -/

/-- The vertices of the component of `v`, without repetitions. -/
def component (x : GraphData) (v : ℕ) : List ℕ :=
  (⟨x.1, x.2⟩ : Graph).distinctVertices.filter fun u =>
    decide (u ∈ Graph.RotationCertificate.componentVertices ⟨x.1, x.2⟩ v)

/-- The least vertex of each component. -/
def representatives (x : GraphData) : List ℕ :=
  (⟨x.1, x.2⟩ : Graph).distinctVertices.filter fun v =>
    (component x v).all fun u => decide (v ≤ u)

/-- The edges of the 5-spanner: the construction for each component. -/
def spannerEdges (x : GraphData) : List (ℕ × ℕ) :=
  (representatives x).flatMap fun v => treeEdges (cliqueTree x.2 (component x v)) (component x v)

end Peleg1989.ListConstruction
