# General mathematics

What the paper's sections and the cited results use and that is not about spanners.

| Module | Contents |
| --- | --- |
| [`Chordal/`](Chordal) | chordal graphs: induced cycles, simplicial vertices and Dirac's theorem, maximal cliques, clique trees and their subtrees, the Helly property of the subtrees of a tree |
| [`RootedTree.lean`](RootedTree.lean) | ancestors, depths and paths of a tree with a root, by distances |
| [`Combinatorics/`](Combinatorics) | the sum of the degrees with `Set.ncard`; shortest-paths trees; trees from parent pointers |
| [`LargeGirth.lean`](LargeGirth.lean) | dense graphs of large girth, by maximality |
| [`Cube.lean`](Cube.lean) | the hypercubes: degree, girth, products |
| [`InformationTheory/HammingCode.lean`](InformationTheory/HammingCode.lean) | dominating sets of the binary words from Hamming codes |
| [`PlaneDrawing.lean`](PlaneDrawing.lean), [`SimpleRotation.lean`](SimpleRotation.lean) | at most `3n - 6` edges for a simple graph drawn in the plane without crossings |
| [`ClusterPartition.lean`](ClusterPartition.lean) | partitions of a graph into connected clusters of small radius, and their density |
| [`PolyTime.lean`](PolyTime.lean) | polynomial time, NP and NP-completeness of the Challenge, as those of CSLib Frontier |

The modules import Mathlib, CSLib Frontier, and, where they use a definition of the Challenge (a chordal
graph, the cube, polynomial time), [`Defs.lean`](../Defs.lean). They import nothing of `External/` or of
the paper's sections. The theory of chordal graphs would fit Mathlib's `Combinatorics/SimpleGraph/`.
