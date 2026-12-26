module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Relation
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-! # Peleg, Schäffer 1989: the statements of record

D. Peleg and A. A. Schäffer, *Graph spanners*, J. Graph Theory 13 (1989) 99–116,
<https://doi.org/10.1002/jgt.3190130114>.

A `t`-spanner of a graph `G` is a subgraph with the same vertices whose distances are at most `t`
times those of `G`. The paper gives upper and lower bounds on the number of edges of the spanners of
general graphs, of chordal graphs and of directed graphs. The theorems below are its main results,
with `sorry` proofs.

* Graphs are Mathlib's `SimpleGraph` and directed graphs are Mathlib's `Digraph`, on finite types of
  vertices; `n` is the number of vertices, and `G.edgeSet.ncard` the number of edges. The paper
  defines spanners of connected graphs. In a disconnected graph, `IsSpanner` compares the distances
  of the vertices that a path joins. The upper bounds hold for all graphs, and the graphs of the
  lower bounds are connected.
* `isSpanner_iff_of_connected`, `lemma2_1`, `mem_spannerProblem_iff` and
  `mem_directedSpannerProblem_iff` tie the definitions to the definition of the paper, to its Lemma
  2.1, and to graphs on the vertices `0, …, n - 1`.
* `theorem2_2`, `theorem2_2_two` and `directed_npComplete`: deciding whether a graph has a
  `t`-spanner with at most `m` edges is NP-complete. Polynomial time is that of CSLib's multi-tape
  Turing machines, and instances are lists of numbers in binary.
* `theorem2_4`, `corollary2_5`, `corollary2_6`, `theorem3_2`, `lemma2_10`, `theorem3_7` and
  `theorem3_18` are the upper bounds. The bounds `O(f)` are given with their constants. Where the
  paper says that a spanner can be constructed in polynomial time, a second theorem, whose name ends
  in `_polyTime`, says that one algorithm computes such a spanner for every graph. In Theorem 2.4,
  the number `k` is part of the input, next to the graph, as a ratio `a / b` of two integers.
* `theorem2_9`, `lemma3_3`, `lemma4_1` and `theorem4_2` are the lower bounds. "There exist
  infinitely many `n`-vertex graphs" is proved for every large `n`. The number `r` of Theorem 2.9
  and that of Corollary 2.6 are real numbers.
* Lemma 4.1 is stated for `n ≥ 2`: the only directed graph with one vertex and no loop has no edge.
  `lemma4_1` gives graphs whose edge-connectivity is between `n / (2 t²)` and `n / t² + 1`, so that
  they are strongly connected, and `lemma4_1_printed` gives graphs with the printed bound
  `O(n / t²)`, which a strongly connected graph cannot meet for all `n < t²`. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Peleg1989

/-! ### Spanners -/

section Spanners

variable {V : Type*}

/-- `G'` is a `t`-spanner of `G`: a subgraph with the same vertices such that
`dist(u, v, G') / dist(u, v, G) ≤ t` for all vertices `u`, `v`. The paper defines spanners of
connected graphs; in a disconnected graph the condition is asked of the vertices joined by a path of
`G`, so that `G'` spans each component. -/
def IsSpanner (G G' : SimpleGraph V) (t : ℝ) : Prop :=
  G' ≤ G ∧ ∀ u v, G.Reachable u v → G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t * G.dist u v

/-- A directed walk of `n` arcs of `D` leads from `u` to `v`. -/
def HasWalk (D : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, D.Adj u w ∧ HasWalk D n w v

/-- A directed path of `D` leads from `u` to `v`. -/
def Reaches (D : Digraph V) (u v : V) : Prop := ∃ n, HasWalk D n u v

/-- The distance from `u` to `v` in the directed graph `D`: the least number of arcs of a directed
walk from `u` to `v` (and `0` when there is none). -/
noncomputable def ddist (D : Digraph V) (u v : V) : ℕ := sInf {n | HasWalk D n u v}

/-- `D'` is a `t`-spanner of the directed graph `D`: a subgraph with the same vertices such that
`dist(u, v, D') / dist(u, v, D) ≤ t` whenever a directed path of `D` leads from `u` to `v`. -/
def IsDirectedSpanner (D D' : Digraph V) (t : ℝ) : Prop :=
  D' ≤ D ∧ ∀ u v, Reaches D u v → Reaches D' u v ∧ (ddist D' u v : ℝ) ≤ t * ddist D u v

/-- The arcs of a directed graph. -/
def arcs (D : Digraph V) : Set (V × V) := {a | D.Adj a.1 a.2}

/-- The directed graph `D` without the arcs of `F`. -/
def deleteArcs (D : Digraph V) (F : Set (V × V)) : Digraph V where
  Adj u v := D.Adj u v ∧ (u, v) ∉ F

/-- The (strong) edge-connectivity of a finite directed graph: the least number of arcs whose
removal leaves a directed graph that is not strongly connected. -/
noncomputable def edgeConnectivity (D : Digraph V) : ℕ :=
  sInf {k | ∃ F ⊆ arcs D, F.ncard = k ∧ ¬ ∀ u v, Reaches (deleteArcs D F) u v}

end Spanners

/-! ### Classes of graphs -/

section Graphs

variable {V : Type*}

/-- A graph is chordal if it contains no induced cycle of length greater than 3. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ n, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g G)

/-- A graph is split if its vertices can be partitioned into two sets `X` and `Y` such that `X`
induces a clique and `Y` is an independent set. -/
def IsSplit (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, IsCompl X Y ∧ G.IsClique X ∧ G.IsIndepSet Y

/-- The `d`-dimensional cube: its vertices are the binary words of length `d`, and two words are
adjacent when they differ in exactly one position. -/
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

end Graphs

/-! ### Polynomial time and NP-completeness -/

section Complexity

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `f` is computable in polynomial time: a multi-tape Turing machine with a binary alphabet and
finitely many states computes `encOut (f a)` from `encIn a` within time and space bounded by
polynomially bounded functions of the length of `encIn a`. -/
def PolyTime {α β : Type} (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- The problems with polynomial-time verifiers: `a ∈ A` exactly when some certificate of length
`p (enc a).length` is accepted. -/
def NP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool), PolyTime V (encProd enc encBits) encBool ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true}

/-- `A` reduces to `B` in polynomial time. -/
def PolyTimeReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α)
    (B : Set β) : Prop :=
  ∃ f : α → β, PolyTime f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- `B` is NP-complete: it is in NP, and every problem of NP, with any encoding of its instances,
reduces to `B` in polynomial time. -/
def NPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  B ∈ NP encB ∧ ∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (A : Set α), A ∈ NP enc →
    PolyTimeReducible enc encB A B

/-- The data of a graph: the list of its vertices and the list of its edges. -/
abbrev GraphData : Type := List ℕ × List (ℕ × ℕ)

/-- The simple graph with the vertices listed in `x.1` and the edges listed in `x.2`: two distinct
vertices are adjacent when `x.2` lists their pair, in either order. Repetitions, loops and pairs
with an unlisted vertex change nothing. -/
def graph (x : GraphData) : SimpleGraph {v // v ∈ x.1} :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ x.2

/-- The directed graph with the vertices listed in `x.1` and the arcs listed in `x.2`, without
loops. -/
def digraph (x : GraphData) : Digraph {v // v ∈ x.1} where
  Adj u v := u ≠ v ∧ (u.val, v.val) ∈ x.2

/-- A list of pairs of numbers is encoded with all numbers in binary. -/
def encEdges : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

/-- A graph is encoded as the list of its vertices and the list of its edges, in binary. -/
def encGraph : GraphData ↪ List Bool := encProd (encList encNat) encEdges

/-- An instance of the spanner problem is a graph with the integers `t` and `m`, in binary. -/
def encInstance : GraphData × ℕ × ℕ ↪ List Bool := encProd encGraph (encProd encNat encNat)

/-- The spanner problem of Theorem 2.2: the graphs `G` and the integers `t, m ≥ 1` such that `G` has
a `t`-spanner with `m` or fewer edges. -/
def SpannerProblem : Set (GraphData × ℕ × ℕ) :=
  {x | 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
    ∃ G', IsSpanner (graph x.1) G' x.2.1 ∧ G'.edgeSet.ncard ≤ x.2.2}

/-- The spanner problem for directed graphs. -/
def DirectedSpannerProblem : Set (GraphData × ℕ × ℕ) :=
  {x | 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
    ∃ D', IsDirectedSpanner (digraph x.1) D' x.2.1 ∧ (arcs D').ncard ≤ x.2.2}

end Complexity

end Peleg1989

-- END SHARED DEFINITIONS

namespace Peleg1989Challenge

open Peleg1989

/-! ### The definitions -/

/-- For a connected graph `G`, a `t`-spanner is a connected subgraph `G' = (V, E')` such that
`dist(u, v, G') / dist(u, v, G) ≤ t` for all `u, v ∈ V`, as the paper defines it. -/
theorem isSpanner_iff_of_connected {V : Type*} {G G' : SimpleGraph V} (hG : G.Connected) (t : ℝ) :
    IsSpanner G G' t ↔ G' ≤ G ∧ G'.Connected ∧
      ∀ u v, u ≠ v → (G'.dist u v : ℝ) / G.dist u v ≤ t := by
  sorry

/-- **Lemma 2.1** (`lem:2.1`). The subgraph `G' = (V, E')` is a `t`-spanner of the graph
`G = (V, E)` iff for every `(u, v) ∈ E`, `dist(u, v, G') ≤ t`. -/
theorem lemma2_1 {V : Type*} {G G' : SimpleGraph V} (hG : G' ≤ G) (t : ℝ) :
    IsSpanner G G' t ↔ ∀ u v, G.Adj u v → G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t := by
  sorry

/-- The spanner problem on a graph `G` with the vertices `0, …, n - 1`, given by any list `E` of its
edges. -/
theorem mem_spannerProblem_iff {n : ℕ} (G : SimpleGraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ SpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ G', IsSpanner G G' t ∧ G'.edgeSet.ncard ≤ m := by
  sorry

/-- The spanner problem on a directed graph `D` with the vertices `0, …, n - 1` and without loops,
given by any list `E` of its arcs. -/
theorem mem_directedSpannerProblem_iff {n : ℕ} (D : Digraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, D.Adj i j ↔ i ≠ j ∧ (i.val, j.val) ∈ E) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ DirectedSpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ D', IsDirectedSpanner D D' t ∧ (arcs D').ncard ≤ m := by
  sorry

/-! ### General graphs -/

/-- **Theorem 2.2** (`thm:2.2`). The problem of determining, for a given graph `G = (V, E)` and two
integers `t, m ≥ 1`, whether `G` has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem theorem2_2 : NPComplete encInstance SpannerProblem := by
  sorry

/-- **Theorem 2.2** (`thm:2.2.two`), the case that its proof reduces to: the problem is NP-complete
even for fixed `t = 2`, and for connected graphs. -/
theorem theorem2_2_two :
    NPComplete encInstance {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} := by
  sorry

/-- **Theorem 2.4** (`thm:2.4`). For every `n`-vertex graph `G` and for every `1 < k < n`, there
exists a `(4 log_k n + 1)`-spanner with at most `k n` edges. -/
theorem theorem2_4 {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℝ} (hk : 1 < k)
    (hkn : k < Fintype.card V) :
    ∃ G', IsSpanner G G' (4 * Real.logb k (Fintype.card V) + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ k * Fintype.card V := by
  sorry

/-- **Theorem 2.4** (`thm:2.4.alg`), the construction: a polynomial-time algorithm computes, from a
graph and `k = a / b` with `1 < k < n`, the edges of a `(4 log_k n + 1)`-spanner with at most `k n`
edges. -/
theorem theorem2_4_polyTime :
    ∃ f : GraphData × ℕ × ℕ → List (ℕ × ℕ), PolyTime f encInstance encEdges ∧
      ∀ (x : GraphData) (a b : ℕ), 0 < b → b < a → a < b * Nat.card {v // v ∈ x.1} →
        IsSpanner (graph x) (graph (x.1, f (x, a, b)))
          (4 * Real.logb (a / b) (Nat.card {v // v ∈ x.1}) + 1) ∧
        ((graph (x.1, f (x, a, b))).edgeSet.ncard : ℝ) ≤ a / b * Nat.card {v // v ∈ x.1} := by
  sorry

/-- **Corollary 2.5** (`cor:2.5`). For every `n`-vertex graph `G` there exists an
`O(log n)`-spanner with `O(n)` edges. -/
theorem corollary2_5 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G', IsSpanner G G' (4 * Real.logb 2 (Fintype.card V) + 1) ∧
      G'.edgeSet.ncard ≤ 2 * Fintype.card V := by
  sorry

/-- **Corollary 2.5** (`cor:2.5.alg`), the construction. -/
theorem corollary2_5_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * Real.logb 2 (Nat.card {v // v ∈ x.1}) + 1) ∧
      (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} := by
  sorry

/-- **Corollary 2.6** (`cor:2.6`). For every `n`-vertex graph `G` and for every fixed `r ≥ 1`, there
exists a `(4r + 1)`-spanner with `O(n^{1 + 1/r})` edges. The constant of the `O` is 1. -/
theorem corollary2_6 {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℝ} (hr : 1 ≤ r) :
    ∃ G', IsSpanner G G' (4 * r + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + 1 / r) := by
  sorry

/-- **Corollary 2.6** (`cor:2.6.alg`), the construction: for every fixed real `r ≥ 1`, a
polynomial-time algorithm computes a `(4r + 1)`-spanner with at most `n^{1 + 1/r}` edges. -/
theorem corollary2_6_polyTime {r : ℝ} (hr : 1 ≤ r) :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * r + 1) ∧
      ((graph (x.1, f x)).edgeSet.ncard : ℝ) ≤ (Nat.card {v // v ∈ x.1} : ℝ) ^ (1 + 1 / r) := by
  sorry

/-- **Theorem 2.9** (`thm:2.9`). For every `r ≥ 3`, there exist infinitely many `n`-vertex graphs
`G = (V, E)` for which every `(r - 2)`-spanner requires `Ω(n^{1 + 1/r})` edges: one for every large
`n`, connected, and with the constant `1/4`. -/
theorem theorem2_9 {r : ℝ} (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧
      ∀ G', IsSpanner G G' (r - 2) → 1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G'.edgeSet.ncard := by
  sorry

/-- **Lemma 2.10** (`lem:2.10`). For every `d ≥ 0` the `d`-dimensional cube has a 3-spanner with
fewer than `7 · 2^d` edges. -/
theorem lemma2_10 (d : ℕ) : ∃ G', IsSpanner (cube d) G' 3 ∧ G'.edgeSet.ncard < 7 * 2 ^ d := by
  sorry

/-! ### Chordal graphs -/

/-- **Theorem 3.2** (`thm:3.2`). For every `n`-vertex chordal graph `G = (V, E)` there is a
2-spanner `G' = (V, E')` with `O(n^{1.5})` edges. The constant of the `O` is 2. -/
theorem theorem3_2 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 2 ∧
      (G'.edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) ^ (1.5 : ℝ) := by
  sorry

/-- **Lemma 3.3** (`lem:3.3`). There exist infinitely many `n`-vertex chordal graphs `G = (V, E)`
for which every 2-spanner requires `Ω(n^{1.5})` edges. They are split graphs, and there is one,
connected, for every large `n`. -/
theorem lemma3_3 : ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ IsSplit G ∧ IsChordal G ∧
      ∀ G', IsSpanner G G' 2 → c * (n : ℝ) ^ (1.5 : ℝ) ≤ G'.edgeSet.ncard := by
  sorry

/-- **Theorem 3.7** (`thm:3.7`). For every `n`-vertex chordal graph `G = (V, E)` there is a
3-spanner `G' = (V, E')` with `O(n log n)` edges. -/
theorem theorem3_7 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 3 ∧ (G'.edgeSet.ncard : ℝ) ≤
      Nat.card V + Nat.card V * Real.logb 2 (Nat.card V) := by
  sorry

/-- **Theorem 3.18** (`thm:3.18`). Every `n`-vertex chordal graph `G = (V, E)` has a 5-spanner
`G' = (V, E')` with `O(n)` edges, at most `2n - 2`. If `G` is not connected, each component is
considered separately. -/
theorem theorem3_18 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 5 ∧ G'.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  sorry

/-- **Theorem 3.18** (`thm:3.18.alg`), the construction: a polynomial-time algorithm computes, from
a chordal graph, the edges of a 5-spanner with at most `2n - 2` edges. -/
theorem theorem3_18_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧
      ∀ x : GraphData, IsChordal (graph x) →
        IsSpanner (graph x) (graph (x.1, f x)) 5 ∧
          (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} - 2 := by
  sorry

/-! ### Directed graphs -/

/-- **Section 4, NP-completeness** (`text:4-np`). The NP-completeness result is extended to directed
graphs: the problem of determining, for a given directed graph and two integers `t, m ≥ 1`, whether
it has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem directed_npComplete : NPComplete encInstance DirectedSpannerProblem := by
  sorry

/-- **Lemma 4.1** (`lem:4.1`). For every `t ≥ 1` and `n ≥ t` there exists an `n`-vertex directed
graph `G` with `Ω(n² / t²)` edges and `O(n / t²)` directed edge-connectivity for which the only
`t`-spanner is `G` itself. The edge-connectivity is at least `n / (2 t²)` and at most `n / t² + 1`.
For `n = t` the graph of the proof is a directed cycle, whose edge-connectivity is 1, so that no
constant makes it `O(n / t²)` for all `t`. For `n = 1` the only graph without loops has no edge: the
bounds need `n ≥ 2`. -/
theorem lemma4_1 {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D).ncard ∧
        (n : ℝ) / (2 * t ^ 2) ≤ edgeConnectivity D ∧
          (edgeConnectivity D : ℝ) ≤ n / t ^ 2 + 1 ∧
            ∀ D', IsDirectedSpanner D D' t ↔ D' = D := by
  sorry

/-- **Lemma 4.1** (`lem:4.1`), with the printed bound `O(n / t²)` on the edge-connectivity, here
`2 n / t²`. For `n < t² / 2` this bound is less than 1, and leaves only graphs that are not strongly
connected. -/
theorem lemma4_1_printed {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D).ncard ∧
        (edgeConnectivity D : ℝ) ≤ 2 * (n / t ^ 2) ∧
          ∀ D', IsDirectedSpanner D D' t ↔ D' = D := by
  sorry

/-- **Theorem 4.2** (`thm:4.2`). For every `t ≥ 1` there are infinitely many `n`-vertex directed
graphs for which every `t`-spanner requires `Ω(n² / t²)` edges: one for every `n ≥ max(t, 2)`, with
the constant `1/2`. The graphs are strongly connected. -/
theorem theorem4_2 {t : ℕ} (ht : 1 ≤ t) : ∀ n : ℕ, t ≤ n → 2 ≤ n →
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧ (∀ u v, Reaches D u v) ∧
      ∀ D', IsDirectedSpanner D D' t → (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D').ncard := by
  sorry

end Peleg1989Challenge
