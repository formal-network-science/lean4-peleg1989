module

public import Peleg1989.External.Bollobas1978.Girth
public import Peleg1989.Section2.Spanner

/-! # Section 2: graphs without sparse spanners

Lemmas 2.7 and 2.8 and Theorem 2.9. The girth of a graph is Mathlib's `SimpleGraph.egirth`, the
length of a shortest cycle, `⊤` for a graph without cycles. -/

@[expose] public section

namespace Peleg1989

/-- **Lemma 2.7** (`lem:2.7`). For every `r ≥ 1`, there exist infinitely many `n`-vertex graphs
`G = (V, E)` with girth `g ≥ r` and `|E| ≥ (1/4) n^{1 + 1/r}`: one for every large `n`, and
connected. -/
theorem lemma2_7 {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧ (⌈r⌉₊ : ℕ∞) ≤ G.egirth ∧
      1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G.edgeSet.ncard :=
  External.Bollobas1978.exists_girth_ge hr

/-- **Lemma 2.8** (`lem:2.8`). For every `t ≥ 1` and `r ≥ t + 2` and for every graph `G = (V, E)`
with girth `g ≥ r`, the only `t`-spanner of `G` is `G` itself. -/
theorem lemma2_8 {V : Type*} {G : SimpleGraph V} {t r : ℝ} (ht : 1 ≤ t) (hr : t + 2 ≤ r)
    (hG : (⌈r⌉₊ : ℕ∞) ≤ G.egirth) (G' : SimpleGraph V) : IsSpanner G G' t ↔ G' = G := by
  sorry

/-- **Theorem 2.9** (`thm:2.9`). For every `r ≥ 3`, there exist infinitely many `n`-vertex graphs
`G = (V, E)` for which every `(r - 2)`-spanner requires `Ω(n^{1 + 1/r})` edges: one for every large
`n`, connected, and with the constant `1/4`. -/
theorem theorem2_9 {r : ℝ} (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧
      ∀ G', IsSpanner G G' (r - 2) → 1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G'.edgeSet.ncard := by
  sorry

/-- **Section 2, after Corollary 2.6** (`text:2-tight`). For some graphs, the best possible improvements
are only a constant factor from the construction of Corollary 2.6, in the exponent: a
`(4r + 1)`-spanner with `O(n^{1 + 1/r})` edges always exists, and some graphs require
`Ω(n^{1 + 1/(4r + 3)})` edges. -/
theorem corollary2_6_lower_bound {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∀ G', IsSpanner G G' (4 * r + 1) →
      1 / 4 * (n : ℝ) ^ (1 + 1 / (4 * r + 3)) ≤ G'.edgeSet.ncard := by
  sorry

end Peleg1989
