module

public import Peleg1989.Basic.PolyTime
public import Peleg1989.Section2.Spanner

/-! # Section 2: the spanner problems are in NP

"Membership in NP is immediate": the certificate is the set of the edges of the spanner, and the
verifier checks the criterion of Lemma 2.1. -/

@[expose] public section

namespace Peleg1989

/-- The spanner problem is in NP. -/
theorem spannerProblem_mem_NP : SpannerProblem ∈ NP encInstance := by
  sorry

/-- The spanner problem for `t = 2` and connected graphs is in NP. -/
theorem spannerProblem_two_mem_NP :
    {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} ∈ NP encInstance := by
  sorry

/-- The spanner problem for directed graphs is in NP. -/
theorem directedSpannerProblem_mem_NP : DirectedSpannerProblem ∈ NP encInstance := by
  sorry

/-- The spanner problem for directed graphs and `t = 2` is in NP. -/
theorem directedSpannerProblem_two_mem_NP :
    {x ∈ DirectedSpannerProblem | x.2.1 = 2} ∈ NP encInstance := by
  sorry

end Peleg1989
