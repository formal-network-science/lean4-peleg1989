module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Set.Card

/-! # Bollobás 1978: dense graphs of large girth -/

@[expose] public section

namespace External.Bollobas1978

/-- **Lemma 2.7** (`lem:2.7`), from Bollobás (*Extremal Graph Theory*, 1978). For every `r ≥ 1`
there are, for all large `n`, `n`-vertex graphs with girth `g ≥ r` and at least
`(1/4) n^{1 + 1/r}` edges. They can be taken connected. -/
theorem exists_girth_ge {r : ℝ} (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n), G.Connected ∧ (⌈r⌉₊ : ℕ∞) ≤ G.egirth ∧
      1 / 4 * (n : ℝ) ^ (1 + 1 / r) ≤ G.edgeSet.ncard := by
  sorry

end External.Bollobas1978
