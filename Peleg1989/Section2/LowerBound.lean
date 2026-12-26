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
  classical
  constructor
  · intro h
    refine le_antisymm h.1 fun u v huv => ?_
    by_contra huv'
    -- The omitted edge `(u, v)` closes a path of `G'` of length at most `t` to a cycle of `G`.
    obtain ⟨p, hp⟩ := (isSpanner_iff_walk h.1 t).1 h v u huv.symm
    have hcycle : (SimpleGraph.Walk.cons huv (p.bypass.mapLe h.1)).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨p.bypass_isPath.mapLe h.1, fun he => huv' ?_⟩
      rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
      exact p.bypass.adj_of_mem_edges he
    have hle : ⌈r⌉₊ ≤ p.bypass.length + 1 := by
      have := hG.trans hcycle.egirth_le_length
      rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_mapLe] at this
      exact_mod_cast this
    have h₁ : r ≤ p.bypass.length + 1 := (Nat.le_ceil r).trans (by exact_mod_cast hle)
    have h₂ : (p.bypass.length : ℝ) ≤ p.length := by exact_mod_cast p.length_bypass_le_length
    linarith
  · rintro rfl
    exact isSpanner_self G' ht

/-- **Theorem 2.9** (`thm:2.9`). For every `r ≥ 3`, there exist infinitely many `n`-vertex graphs
`G = (V, E)` for which every `(r - 2)`-spanner requires `Ω(n^{1 + 1/r})` edges: one for every large
`n`, connected, and with the constant `1/4`. -/
theorem theorem2_9 {r : ℝ} (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧
      ∀ G', IsSpanner G G' (r - 2) → 1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G'.edgeSet.ncard := by
  obtain ⟨N, hN⟩ := lemma2_7 (r := r) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨G, hconn, hgirth, hedges⟩ := hN n hn
  refine ⟨G, hconn, fun G' hG' => ?_⟩
  obtain rfl := (lemma2_8 (t := r - 2) (by linarith) (by linarith) hgirth G').1 hG'
  exact hedges

/-- **Section 2, after Corollary 2.6** (`text:2-tight`). For some graphs, the best possible
improvements are only a constant factor from the construction of Corollary 2.6, here in the stretch
factor. The construction has the stretch factor `4r + 1` and `O(n^{1 + 1/r})` edges, and for some
graphs every spanner with fewer than `n^{1 + 1/r} / 4` edges has a stretch factor greater than `r -
2`. -/
theorem corollary2_6_lower_bound {r : ℝ} (hr : 3 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∀ (t : ℝ) G', IsSpanner G G' t →
      (G'.edgeSet.ncard : ℝ) < 1 / 4 * (n : ℝ) ^ (1 + 1 / r) → r - 2 < t := by
  obtain ⟨N, hN⟩ := theorem2_9 hr
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨G, hG, h⟩ := hN n hn
  refine ⟨G, hG, fun t G' hG' hcard => ?_⟩
  by_contra! ht
  exact absurd (h G' (hG'.mono ht)) (not_le.2 hcard)

/-- **Section 2, after Corollary 2.6** (`text:2-tight.exponent`), for the exponents of the numbers
of edges: a `(4r + 1)`-spanner with `O(n^{1 + 1/r})` edges always exists, and some graphs require
`Ω(n^{1 + 1/(4r + 3)})` edges. -/
theorem corollary2_6_lower_bound_exponent {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ∀ G', IsSpanner G G' (4 * r + 1) →
      1 / 4 * (n : ℝ) ^ (1 + 1 / (4 * r + 3)) ≤ G'.edgeSet.ncard := by
  have h := theorem2_9 (r := 4 * r + 3) (by linarith)
  rwa [show 4 * r + 3 - 2 = 4 * r + 1 by ring] at h

end Peleg1989
