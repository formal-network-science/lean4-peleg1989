module

public import Mathlib.Data.ZMod.Basic
public import Peleg1989.Section2.Spanner

/-! # Section 4: directed graphs without sparse spanners

The complete bipartite graph with all edges directed one way, Lemma 4.1, Theorem 4.2 and
Figure 10. -/

@[expose] public section

namespace Peleg1989

/-- `D` has at most one directed path between any two nodes. A directed path is given by the list of
its nodes, which are distinct. -/
def UniquePaths {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v, ∀ p q : List V, (u :: p).IsChain D.Adj → (u :: q).IsChain D.Adj →
    (u :: p).Nodup → (u :: q).Nodup → (u :: p).getLast? = some v → (u :: q).getLast? = some v → p = q

/-- **Section 4, graphs with unique paths** (`text:4-unique`). For the directed graphs that have at
most one directed path between any two nodes, no proper subgraph is a spanner. The graphs of the
paper have no loops. -/
theorem eq_of_uniquePaths {V : Type*} {D D' : Digraph V} (hloop : ∀ u, ¬ D.Adj u u)
    (hD : UniquePaths D) {t : ℝ} (h : IsDirectedSpanner D D' t) : D' = D := by
  sorry

/-- The complete bipartite graph `(X, Y, E)` with all edges directed from `X` to `Y`. -/
def bipartiteDigraph (X Y : Type*) : Digraph (X ⊕ Y) where
  Adj u v := u.isLeft ∧ v.isRight

/-- **Section 4, the complete bipartite graph** (`text:4-bipartite`). There are `n`-vertex,
`Ω(n²)`-edge directed graphs that have at most one directed path between any two nodes: the complete
bipartite graph with `|X| = |Y| = n / 2` has `n² / 4` edges. For such graphs no proper subgraph is a
spanner. -/
theorem bipartiteDigraph_spec (m : ℕ) :
    UniquePaths (bipartiteDigraph (Fin m) (Fin m)) ∧
      4 * (arcs (bipartiteDigraph (Fin m) (Fin m))).ncard = (Nat.card (Fin m ⊕ Fin m)) ^ 2 ∧
        ∀ (t : ℝ) D', IsDirectedSpanner (bipartiteDigraph (Fin m) (Fin m)) D' t →
          D' = bipartiteDigraph (Fin m) (Fin m) := by
  sorry

/-- The graph of the proof of Lemma 4.1. Its vertices are `0, …, n - 1`, arranged in a ring, and its
edges are those of `E_l = {i → (i + l t + 1) mod n}` for `0 ≤ l ≤ p`, where `p = ⌊(n - t) / t²⌋`.
For `t = 1` the edges of `E_{n-1}` would be loops, which are left out. -/
def ringDigraph (n t : ℕ) : Digraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ l ≤ (n - t) / t ^ 2, j.val = (i.val + l * t + 1) % n

/-- **Lemma 4.1** (`lem:4.1`), for the graph of its proof. For every `t ≥ 1` and `n ≥ t`, `n ≥ 2`, the
only `t`-spanner of the graph is itself; it has `Ω(n² / t²)` edges, and its directed
edge-connectivity is `Θ(n / t²)` when `n ≥ t²` (and 1 otherwise). -/
theorem ringDigraph_spec {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    (∀ D', IsDirectedSpanner (ringDigraph n t) D' t ↔ D' = ringDigraph n t) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs (ringDigraph n t)).ncard ∧
        (n : ℝ) / (2 * t ^ 2) ≤ edgeConnectivity (ringDigraph n t) ∧
          (edgeConnectivity (ringDigraph n t) : ℝ) ≤ n / t ^ 2 + 1 := by
  sorry

/-- The directed edge-connectivity of the graph of Lemma 4.1 for `t ≥ 2`: it is the number `p + 1` of
the edges that leave a vertex. -/
theorem edgeConnectivity_ringDigraph {t n : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) :
    edgeConnectivity (ringDigraph n t) = (n - t) / t ^ 2 + 1 := by
  sorry

/-- **Lemma 4.1** (`lem:4.1`). For every `t ≥ 1` and `n ≥ t` there exists an `n`-vertex directed graph
`G` with `Ω(n² / t²)` edges and `O(n / t²)` directed edge-connectivity for which the only
`t`-spanner is `G` itself. The edge-connectivity is also `Ω(n / t²)`. For `n = 1` the only graph has
no edge: the bounds need `n ≥ 2`. -/
theorem lemma4_1 {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D).ncard ∧
        (n : ℝ) / (2 * t ^ 2) ≤ edgeConnectivity D ∧
          (edgeConnectivity D : ℝ) ≤ n / t ^ 2 + 1 ∧
            ∀ D', IsDirectedSpanner D D' t ↔ D' = D := by
  sorry

/-- **Theorem 4.2** (`thm:4.2`). For every `t ≥ 1` there are infinitely many `n`-vertex directed graphs
for which every `t`-spanner requires `Ω(n² / t²)` edges: one for every `n ≥ max(t, 2)`, with the
constant `1/2`. -/
theorem theorem4_2 {t : ℕ} (ht : 1 ≤ t) : ∀ n : ℕ, t ≤ n → 2 ≤ n →
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      ∀ D', IsDirectedSpanner D D' t → (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D').ncard := by
  sorry

/-- **Figure 10** (`fig:10`). The graph `G` for `n = 7` and `t = 2`: `p = 1`, and the edges are those of
`E_0`, `i → i + 1`, and those of `E_1`, `i → i + 3`. -/
theorem figure10 : (7 - 2) / 2 ^ 2 = 1 ∧ ∀ i j : Fin 7,
    (ringDigraph 7 2).Adj i j ↔ j = i + 1 ∨ j = i + 3 := by
  sorry

end Peleg1989
