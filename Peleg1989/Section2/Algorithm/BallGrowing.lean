module

public import Peleg1989.Defs

/-! # Ball growing on lists

The algorithm of Lemma 2.3 and Theorem 2.4 for a graph given by the list of its vertices and the
list of its edges. While vertices remain, it takes one of them, `c`, and grows the balls
`B_0 = {c}`, `B_{j+1} = B_j ∪ {the remaining neighbors of B_j}` in the graph of the remaining
vertices, until the test `stop |B_{j+1}| |B_j|` holds. The ball `B_j` is a cluster with the center
`c`, and its vertices are removed. For a real number `k > 1`, the test is `|B_{j+1}| ≤ k |B_j|`; the
algorithm takes the test as a parameter, a function of two numbers.

A ball is a list of pairs `(v, p)`: the vertices `v` of the ball, each with its parent `p`, a
neighbor of `v` in the ball before the one that `v` entered. The center is its own parent. The pairs
of a cluster are the edges of a shortest-paths tree of the cluster rooted at its center (and a loop
at the center, which is no edge of a simple graph). The spanner consists of these trees and of one
edge between each two neighboring clusters.

## Main definitions

* `Peleg1989.BallGrowing.clusters`: the clusters, each with its center.
* `Peleg1989.BallGrowing.spannerEdges`: the edges of the spanner. -/

@[expose] public section

namespace Peleg1989.BallGrowing

/-- Two distinct vertices are adjacent when the list `E` has their pair, in either order. -/
def adj (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide (u ≠ v) && (decide ((u, v) ∈ E) || decide ((v, u) ∈ E))

/-- The vertices of a ball: the first components of its pairs `(v, p)` of a vertex and its
parent. -/
def verts (B : List (ℕ × ℕ)) : List ℕ := B.map Prod.fst

/-- The vertices of `R` outside the ball `B` with a neighbor in `B`. -/
def boundary (E : List (ℕ × ℕ)) (R : List ℕ) (B : List (ℕ × ℕ)) : List ℕ :=
  R.filter fun v => !decide (v ∈ verts B) && B.any fun q => adj E v q.1

/-- The first vertex of the ball `B` that is adjacent to `v`. -/
def parent (E : List (ℕ × ℕ)) (B : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  ((B.find? fun q => adj E v q.1).getD (0, 0)).1

/-- The next ball: `B` and the remaining neighbors of `B`, each with its parent. -/
def nextBall (E : List (ℕ × ℕ)) (R : List ℕ) (B : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  B ++ (boundary E R B).map fun v => (v, parent E B v)

/-- One step of the growth of a ball: the ball stays as it is when the test holds for the sizes of
the next ball and of the ball, and otherwise becomes the next ball. -/
def growStep (E : List (ℕ × ℕ)) (R : List ℕ) (stop : ℕ → ℕ → Bool) (B : List (ℕ × ℕ)) :
    List (ℕ × ℕ) :=
  if stop (nextBall E R B).length B.length then B else nextBall E R B

/-- The ball around `c` at which the growth stops, in the graph of the vertices of `R`. Each step
that does not stop adds a vertex, so that as many steps as there are vertices suffice. -/
def grow (E : List (ℕ × ℕ)) (R : List ℕ) (stop : ℕ → ℕ → Bool) (c : ℕ) : List (ℕ × ℕ) :=
  (growStep E R stop)^[R.length] [(c, c)]

/-- The vertices of `X` outside the clusters of `L`. -/
def remaining (X : List ℕ) (L : List (ℕ × List (ℕ × ℕ))) : List ℕ :=
  X.filter fun v => !L.any fun C => decide (v ∈ verts C.2)

/-- One step of the partition: when `c` remains, the cluster around `c` is added. -/
def addCluster (E : List (ℕ × ℕ)) (X : List ℕ) (stop : ℕ → ℕ → Bool)
    (L : List (ℕ × List (ℕ × ℕ))) (c : ℕ) : List (ℕ × List (ℕ × ℕ)) :=
  if c ∈ remaining X L then L ++ [(c, grow E (remaining X L) stop c)] else L

/-- The clusters of the graph `x`, each with its center, in the order in which the algorithm
constructs them. -/
def clusters (x : GraphData) (stop : ℕ → ℕ → Bool) : List (ℕ × List (ℕ × ℕ)) :=
  x.1.eraseDups.foldl (addCluster x.2 x.1.eraseDups stop) []

/-- The edge `e` joins the balls `B` and `B'`. -/
def joins (B B' : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool :=
  (decide (e.1 ∈ verts B) && decide (e.2 ∈ verts B')) ||
    (decide (e.2 ∈ verts B) && decide (e.1 ∈ verts B'))

/-- The pairs of neighboring clusters of `L`, each pair once: the cluster with the smaller center
comes first. -/
def neighborPairs (E : List (ℕ × ℕ)) (L : List (ℕ × List (ℕ × ℕ))) :
    List ((ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))) :=
  L.flatMap fun C => (L.filter fun D => decide (C.1 < D.1) && E.any (joins C.2 D.2)).map
    fun D => (C, D)

/-- One edge between each two neighboring clusters of `L`: the first one of the list `E`. -/
def joiningEdges (E : List (ℕ × ℕ)) (L : List (ℕ × List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (neighborPairs E L).map fun p => (E.find? (joins p.1.2 p.2.2)).getD (0, 0)

/-- The edges of the spanner made from the clusters of `L`: those of the trees of the clusters and
one edge between each two neighboring clusters. -/
def treesAndJoiningEdges (E : List (ℕ × ℕ)) (L : List (ℕ × List (ℕ × ℕ))) : List (ℕ × ℕ) :=
  (L.flatMap Prod.snd) ++ joiningEdges E L

/-- The edges of the spanner of the graph `x`. -/
def spannerEdges (x : GraphData) (stop : ℕ → ℕ → Bool) : List (ℕ × ℕ) :=
  treesAndJoiningEdges x.2 (clusters x stop)

end Peleg1989.BallGrowing
