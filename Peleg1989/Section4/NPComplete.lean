module

public import Peleg1989.Section2.NPComplete

/-! # Section 4: finding a sparsest spanner of a directed graph is NP-complete -/

@[expose] public section

namespace Peleg1989

/-- **Section 4, NP-completeness** (`text:4-np`). The NP-completeness result is extended to directed
graphs: the problem of determining, for a given directed graph and two integers `t, m ≥ 1`, whether
it has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem directed_npComplete : NPComplete encInstance DirectedSpannerProblem := by
  sorry

/-- The directed problem is NP-complete for fixed `t = 2`. -/
theorem directed_npComplete_two :
    NPComplete encInstance {x ∈ DirectedSpannerProblem | x.2.1 = 2} := by
  sorry

end Peleg1989
