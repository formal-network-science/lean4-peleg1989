module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Peleg1989.Basic.ClusterPartition

/-! # Awerbuch 1985: partitions into clusters of logarithmic radius -/

@[expose] public section

namespace External.Awerbuch1985

open Peleg1989

/-- **Lemma 2.3** (`lem:2.3`), from Awerbuch (1985). Every `n`-vertex graph `G` has, for every
`1 < k < n`, a `(log_k n)`-partition `P` with density `ρ(P) ≤ (k - 1) n`. -/
theorem exists_partition {V : Type*} [Fintype V] (G : SimpleGraph V) {k : ℝ} (hk : 1 < k)
    (hkn : k < Fintype.card V) :
    ∃ P, IsClusterPartition G (Real.logb k (Fintype.card V)) P ∧
      (density G P : ℝ) ≤ (k - 1) * Fintype.card V := by
  sorry

end External.Awerbuch1985
