module

public import Peleg1989.Defs

/-! # Section 2: the edge criterion for spanners

Lemma 2.1, for undirected and for directed graphs, in the forms that the constructions use. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- **Lemma 2.1** (`lem:2.1`). The subgraph `G' = (V, E')` is a `t`-spanner of the graph
`G = (V, E)` iff for every `(u, v) ∈ E`, `dist(u, v, G') ≤ t`. -/
theorem lemma2_1 {G G' : SimpleGraph V} (hG : G' ≤ G) (t : ℝ) :
    IsSpanner G G' t ↔ ∀ u v, G.Adj u v → G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t := by
  sorry

/-- For a connected graph `G`, a `t`-spanner is a connected subgraph `G' = (V, E')` such that
`dist(u, v, G') / dist(u, v, G) ≤ t` for all `u, v ∈ V`, as the paper defines it. -/
theorem isSpanner_iff_of_connected {G G' : SimpleGraph V} (hG : G.Connected) (t : ℝ) :
    IsSpanner G G' t ↔ G' ≤ G ∧ G'.Connected ∧
      ∀ u v, u ≠ v → (G'.dist u v : ℝ) / G.dist u v ≤ t := by
  sorry

/-- Lemma 2.1 with walks: `G'` is a `t`-spanner of `G` iff the endpoints of every edge of `G` are
joined by a walk of `G'` of length at most `t`. -/
theorem isSpanner_iff_walk {G G' : SimpleGraph V} (hG : G' ≤ G) (t : ℝ) :
    IsSpanner G G' t ↔ ∀ u v, G.Adj u v → ∃ p : G'.Walk u v, (p.length : ℝ) ≤ t := by
  sorry

/-- A graph is its own `t`-spanner for every `t ≥ 1`. -/
theorem isSpanner_self (G : SimpleGraph V) {t : ℝ} (ht : 1 ≤ t) : IsSpanner G G t := by
  sorry

/-- A `t`-spanner is a `t'`-spanner for every `t' ≥ t`. -/
theorem IsSpanner.mono {G G' : SimpleGraph V} {t t' : ℝ} (h : IsSpanner G G' t) (ht : t ≤ t') :
    IsSpanner G G' t' := by
  sorry

/-- Isomorphic graphs have the same spanners, up to the isomorphism. -/
theorem IsSpanner.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {G' : SimpleGraph V} {t : ℝ} (h : IsSpanner G G' t) :
    IsSpanner H (G'.map e.toEquiv.toEmbedding) t := by
  sorry

/-! ### Directed graphs -/

theorem hasWalk_one {D : Digraph V} {u v : V} : HasWalk D 1 u v ↔ D.Adj u v := by
  sorry

theorem HasWalk.append {D : Digraph V} {m n : ℕ} {u v w : V} (h : HasWalk D m u v)
    (h' : HasWalk D n v w) : HasWalk D (m + n) u w := by
  sorry

theorem HasWalk.mono {D D' : Digraph V} (hD : D ≤ D') {n : ℕ} {u v : V} (h : HasWalk D n u v) :
    HasWalk D' n u v := by
  sorry

/-- The distance is attained by a walk. -/
theorem hasWalk_ddist {D : Digraph V} {u v : V} (h : Reaches D u v) :
    HasWalk D (ddist D u v) u v := by
  sorry

theorem ddist_le {D : Digraph V} {n : ℕ} {u v : V} (h : HasWalk D n u v) : ddist D u v ≤ n := by
  sorry

theorem reaches_iff_reflTransGen {D : Digraph V} {u v : V} :
    Reaches D u v ↔ Relation.ReflTransGen D.Adj u v := by
  sorry

/-- **Lemma 2.1** for directed graphs. -/
theorem lemma2_1_directed {D D' : Digraph V} (hD : D' ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    IsDirectedSpanner D D' t ↔
      ∀ u v, D.Adj u v → Reaches D' u v ∧ (ddist D' u v : ℝ) ≤ t := by
  sorry

/-- Lemma 2.1 for directed graphs, with walks. -/
theorem isDirectedSpanner_iff_walk {D D' : Digraph V} (hD : D' ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    IsDirectedSpanner D D' t ↔ ∀ u v, D.Adj u v → ∃ n, HasWalk D' n u v ∧ (n : ℝ) ≤ t := by
  sorry

end Peleg1989
