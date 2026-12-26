module

public import Peleg1989.Section2.Algorithm
public import Peleg1989.Section2.Planar
public import Peleg1989.Section3.Algorithm
public import Peleg1989.Section3.Example
public import Peleg1989.Section3.Separation
public import Peleg1989.Section3.SplitGraph
public import Peleg1989.Section4.LowerBound
public import Peleg1989.Section4.NPComplete

/-! # Peleg, Schäffer 1989: the proofs of the statements of record

Each theorem of `Peleg1989.Challenge`, restated word for word in the namespace `Peleg1989Challenge`
and proved from the library, of which this module is the entry point. -/

@[expose] public section

namespace Peleg1989Challenge

open Peleg1989

/-! ### The definitions -/

/-- For a connected graph `G`, a `t`-spanner is a connected subgraph `G' = (V, E')` such that
`dist(u, v, G') / dist(u, v, G) ≤ t` for all `u, v ∈ V`, as the paper defines it. -/
theorem isSpanner_iff_of_connected {V : Type*} {G G' : SimpleGraph V} (hG : G.Connected) (t : ℝ) :
    IsSpanner G G' t ↔ G' ≤ G ∧ G'.Connected ∧
      ∀ u v, u ≠ v → (G'.dist u v : ℝ) / G.dist u v ≤ t :=
  Peleg1989.isSpanner_iff_of_connected hG t

/-- **Lemma 2.1** (`lem:2.1`). The subgraph `G' = (V, E')` is a `t`-spanner of the graph
`G = (V, E)` iff for every `(u, v) ∈ E`, `dist(u, v, G') ≤ t`. -/
theorem lemma2_1 {V : Type*} {G G' : SimpleGraph V} (hG : G' ≤ G) (t : ℝ) :
    IsSpanner G G' t ↔ ∀ u v, G.Adj u v → G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t :=
  Peleg1989.lemma2_1 hG t

/-- The spanner problem on a graph `G` with the vertices `0, …, n - 1`, given by any list `E` of its
edges. -/
theorem mem_spannerProblem_iff {n : ℕ} (G : SimpleGraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ SpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ G', IsSpanner G G' t ∧ G'.edgeSet.ncard ≤ m :=
  Peleg1989.mem_spannerProblem_iff G hE t m

/-- The spanner problem on a directed graph `D` with the vertices `0, …, n - 1` and without loops,
given by any list `E` of its arcs. -/
theorem mem_directedSpannerProblem_iff {n : ℕ} (D : Digraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, D.Adj i j ↔ i ≠ j ∧ (i.val, j.val) ∈ E) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ DirectedSpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ D', IsDirectedSpanner D D' t ∧ (arcs D').ncard ≤ m :=
  Peleg1989.mem_directedSpannerProblem_iff D hE t m

/-! ### General graphs -/

/-- **Theorem 2.2** (`thm:2.2`). The problem of determining, for a given graph `G = (V, E)` and two
integers `t, m ≥ 1`, whether `G` has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem theorem2_2 : NPComplete encInstance SpannerProblem :=
  Peleg1989.theorem2_2

/-- **Theorem 2.2** (`thm:2.2.two`), the case that its proof reduces to: the problem is NP-complete
even for fixed `t = 2`, and for connected graphs. -/
theorem theorem2_2_two :
    NPComplete encInstance {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} :=
  Peleg1989.theorem2_2_two

/-- **Theorem 2.4** (`thm:2.4`). For every `n`-vertex graph `G` and for every `1 < k < n`, there
exists a `(4 log_k n + 1)`-spanner with at most `k n` edges. -/
theorem theorem2_4 {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℝ} (hk : 1 < k)
    (_hkn : k < Fintype.card V) :
    ∃ G', IsSpanner G G' (4 * Real.logb k (Fintype.card V) + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ k * Fintype.card V :=
  Peleg1989.theorem2_4 G hk

/-- **Theorem 2.4** (`thm:2.4.alg`), the construction: a polynomial-time algorithm computes, from a
graph and `k = a / b` with `1 < k < n`, the edges of a `(4 log_k n + 1)`-spanner with at most `k n`
edges. -/
theorem theorem2_4_polyTime :
    ∃ f : GraphData × ℕ × ℕ → List (ℕ × ℕ), PolyTime f encInstance encEdges ∧
      ∀ (x : GraphData) (a b : ℕ), 0 < b → b < a → a < b * Nat.card {v // v ∈ x.1} →
        IsSpanner (graph x) (graph (x.1, f (x, a, b)))
          (4 * Real.logb (a / b) (Nat.card {v // v ∈ x.1}) + 1) ∧
        ((graph (x.1, f (x, a, b))).edgeSet.ncard : ℝ) ≤ a / b * Nat.card {v // v ∈ x.1} :=
  let ⟨f, hf, h⟩ := Peleg1989.theorem2_4_polyTime
  ⟨f, hf, fun x a b hb hab _ => h x a b hb hab⟩

/-- **Corollary 2.5** (`cor:2.5`). For every `n`-vertex graph `G` there exists an
`O(log n)`-spanner with `O(n)` edges. -/
theorem corollary2_5 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ∃ G', IsSpanner G G' (4 * Real.logb 2 (Fintype.card V) + 1) ∧
      G'.edgeSet.ncard ≤ 2 * Fintype.card V :=
  Peleg1989.corollary2_5 G

/-- **Corollary 2.5** (`cor:2.5.alg`), the construction. -/
theorem corollary2_5_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * Real.logb 2 (Nat.card {v // v ∈ x.1}) + 1) ∧
      (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} :=
  Peleg1989.corollary2_5_polyTime

/-- **Corollary 2.6** (`cor:2.6`). For every `n`-vertex graph `G` and for every fixed `r ≥ 1`, there
exists a `(4r + 1)`-spanner with `O(n^{1 + 1/r})` edges. The constant of the `O` is 1. -/
theorem corollary2_6 {V : Type*} [Fintype V] (G : SimpleGraph V) {r : ℝ} (hr : 1 ≤ r) :
    ∃ G', IsSpanner G G' (4 * r + 1) ∧
      (G'.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ (1 + 1 / r) :=
  Peleg1989.corollary2_6 G hr

/-- **Corollary 2.6** (`cor:2.6.alg`), the construction: for every fixed real `r ≥ 1`, a
polynomial-time algorithm computes a `(4r + 1)`-spanner with at most `n^{1 + 1/r}` edges. -/
theorem corollary2_6_polyTime {r : ℝ} (hr : 1 ≤ r) :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧ ∀ x : GraphData,
      IsSpanner (graph x) (graph (x.1, f x)) (4 * r + 1) ∧
      ((graph (x.1, f x)).edgeSet.ncard : ℝ) ≤ (Nat.card {v // v ∈ x.1} : ℝ) ^ (1 + 1 / r) :=
  Peleg1989.corollary2_6_polyTime hr

/-- **Theorem 2.9** (`thm:2.9`). For every `r ≥ 3`, there exist infinitely many `n`-vertex graphs
`G = (V, E)` for which every `(r - 2)`-spanner requires `Ω(n^{1 + 1/r})` edges: one for every large
`n`, connected, and with the constant `1/4`. -/
theorem theorem2_9 {r : ℝ} (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧
      ∀ G', IsSpanner G G' (r - 2) → 1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G'.edgeSet.ncard :=
  Peleg1989.theorem2_9 hr

/-- **Lemma 2.10** (`lem:2.10`). For every `d ≥ 0` the `d`-dimensional cube has a 3-spanner with
fewer than `7 · 2^d` edges. -/
theorem lemma2_10 (d : ℕ) : ∃ G', IsSpanner (cube d) G' 3 ∧ G'.edgeSet.ncard < 7 * 2 ^ d :=
  Peleg1989.lemma2_10 d

/-! ### Chordal graphs -/

/-- **Theorem 3.2** (`thm:3.2`). For every `n`-vertex chordal graph `G = (V, E)` there is a
2-spanner `G' = (V, E')` with `O(n^{1.5})` edges. The constant of the `O` is 2. -/
theorem theorem3_2 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 2 ∧
      (G'.edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) ^ (1.5 : ℝ) :=
  Peleg1989.theorem3_2 hG

/-- **Lemma 3.3** (`lem:3.3`). There exist infinitely many `n`-vertex chordal graphs `G = (V, E)`
for which every 2-spanner requires `Ω(n^{1.5})` edges. They are split graphs, and there is one,
connected, for every large `n`. -/
theorem lemma3_3 : ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
    G.Connected ∧ IsSplit G ∧ IsChordal G ∧
      ∀ G', IsSpanner G G' 2 → c * (n : ℝ) ^ (1.5 : ℝ) ≤ G'.edgeSet.ncard :=
  Peleg1989.lemma3_3

/-- **Theorem 3.7** (`thm:3.7`). For every `n`-vertex chordal graph `G = (V, E)` there is a
3-spanner `G' = (V, E')` with `O(n log n)` edges. -/
theorem theorem3_7 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 3 ∧ (G'.edgeSet.ncard : ℝ) ≤
      Nat.card V + Nat.card V * Real.logb 2 (Nat.card V) :=
  Peleg1989.theorem3_7 hG

/-- **Theorem 3.18** (`thm:3.18`). Every `n`-vertex chordal graph `G = (V, E)` has a 5-spanner
`G' = (V, E')` with `O(n)` edges, at most `2n - 2`. If `G` is not connected, each component is
considered separately. -/
theorem theorem3_18 {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 5 ∧ G'.edgeSet.ncard ≤ 2 * Nat.card V - 2 :=
  Peleg1989.theorem3_18 hG

/-- **Theorem 3.18** (`thm:3.18.alg`), the construction: a polynomial-time algorithm computes, from
a chordal graph, the edges of a 5-spanner with at most `2n - 2` edges. -/
theorem theorem3_18_polyTime :
    ∃ f : GraphData → List (ℕ × ℕ), PolyTime f encGraph encEdges ∧
      ∀ x : GraphData, IsChordal (graph x) →
        IsSpanner (graph x) (graph (x.1, f x)) 5 ∧
          (graph (x.1, f x)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ x.1} - 2 :=
  Peleg1989.theorem3_18_polyTime

/-! ### Directed graphs -/

/-- **Section 4, NP-completeness** (`text:4-np`). The NP-completeness result is extended to directed
graphs: the problem of determining, for a given directed graph and two integers `t, m ≥ 1`, whether
it has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem directed_npComplete : NPComplete encInstance DirectedSpannerProblem :=
  Peleg1989.directed_npComplete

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
            ∀ D', IsDirectedSpanner D D' t ↔ D' = D :=
  Peleg1989.lemma4_1 ht htn hn

/-- **Lemma 4.1** (`lem:4.1`), with the printed bound `O(n / t²)` on the edge-connectivity, here
`2 n / t²`. For `n < t² / 2` this bound is less than 1, and leaves only graphs that are not strongly
connected. -/
theorem lemma4_1_printed {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D).ncard ∧
        (edgeConnectivity D : ℝ) ≤ 2 * (n / t ^ 2) ∧
          ∀ D', IsDirectedSpanner D D' t ↔ D' = D :=
  Peleg1989.lemma4_1_printed ht htn hn

/-- **Theorem 4.2** (`thm:4.2`). For every `t ≥ 1` there are infinitely many `n`-vertex directed
graphs for which every `t`-spanner requires `Ω(n² / t²)` edges: one for every `n ≥ max(t, 2)`, with
the constant `1/2`. The graphs are strongly connected. -/
theorem theorem4_2 {t : ℕ} (ht : 1 ≤ t) : ∀ n : ℕ, t ≤ n → 2 ≤ n →
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧ (∀ u v, Reaches D u v) ∧
      ∀ D', IsDirectedSpanner D D' t → (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D').ncard :=
  Peleg1989.theorem4_2 ht

end Peleg1989Challenge
