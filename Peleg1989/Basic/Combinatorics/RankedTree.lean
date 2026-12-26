module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # Trees from parent pointers

A graph in which every vertex but one is adjacent to exactly one vertex of smaller rank, its parent,
and no two adjacent vertices have the same rank, is a tree. -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A graph is a tree if adjacent vertices have different ranks, every vertex but `r` has a neighbor
of smaller rank, and no vertex has two of them. -/
theorem isTree_of_rank (r : V) (rank : V → ℕ) (hne : ∀ u v, G.Adj u v → rank u ≠ rank v)
    (hlower : ∀ v, v ≠ r → ∃ u, G.Adj v u ∧ rank u < rank v)
    (hunique : ∀ v u u', G.Adj v u → G.Adj v u' → rank u < rank v → rank u' < rank v → u = u') :
    G.IsTree := by
  classical
  have hreach : ∀ n v, rank v = n → G.Reachable v r := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hvr : v = r
      · rw [hvr]
      · obtain ⟨u, huv, hlt⟩ := hlower v hvr
        exact huv.reachable.trans (ih (rank u) (hv ▸ hlt) u rfl)
  have : Nonempty V := ⟨r⟩
  refine ⟨⟨fun u v => (hreach _ u rfl).trans (hreach _ v rfl).symm⟩, fun v c hc => ?_⟩
  -- The vertex of largest rank of a cycle has two neighbors of smaller rank.
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image rank ⟨v, by simp⟩
  rw [List.mem_toFinset] at hw
  have hc' : (c.rotate w hw).IsCycle := hc.rotate hw
  have hlt : ∀ u, G.Adj w u → u ∈ (c.rotate w hw).support → rank u < rank w := fun u hu hus =>
    lt_of_le_of_ne (hmax u (List.mem_toFinset.2 ((c.mem_support_rotate_iff w hw).1 hus)))
      (hne w u hu).symm
  have h₁ := (c.rotate w hw).adj_snd hc'.not_nil
  have h₂ := ((c.rotate w hw).adj_penultimate hc'.not_nil).symm
  exact hc'.snd_ne_penultimate (hunique w _ _ h₁ h₂
    (hlt _ h₁ ((c.rotate w hw).getVert_mem_support _))
    (hlt _ h₂ ((c.rotate w hw).getVert_mem_support _)))

end SimpleGraph
