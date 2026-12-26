module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

/-! # Partitions of a graph into connected clusters of small radius -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- `P` is a `k`-partition of the graph `G`: a collection of clusters `(c, C)` with `c ∈ C ⊆ V`,
such that the clusters form a complete disjoint partition of `V`, the subgraph induced by each
cluster is connected, and every `u ∈ C` is at distance at most `k` from the center `c`. The distance
is that of the subgraph induced by the cluster: the proof of Theorem 2.4 takes a shortest-paths tree
of each cluster inside it. -/
structure IsClusterPartition (G : SimpleGraph V) (k : ℝ) (P : Finset (V × Finset V)) : Prop where
  center_mem : ∀ p ∈ P, p.1 ∈ p.2
  exists_mem : ∀ v, ∃ p ∈ P, v ∈ p.2
  disjoint : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint p.2 q.2
  connected : ∀ p ∈ P, (G.induce (p.2 : Set V)).Connected
  dist_le : ∀ p ∈ P, ∀ u c : (p.2 : Set V), c.1 = p.1 →
    ((G.induce (p.2 : Set V)).dist u c : ℝ) ≤ k

/-- The density `ρ(P)`: the number of pairs of clusters `C_i, C_j ∈ P` that are connected by an
edge. -/
noncomputable def density (G : SimpleGraph V) (P : Finset (V × Finset V)) : ℕ :=
  {e : Sym2 (V × Finset V) | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ e = s(p, q) ∧
    ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w}.ncard

end Peleg1989
