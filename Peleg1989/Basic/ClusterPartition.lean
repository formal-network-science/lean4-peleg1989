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

/-- The pairs of neighboring clusters, which the density counts, are finitely many. -/
theorem finite_neighboringPairs (G : SimpleGraph V) (P : Finset (V × Finset V)) :
    {e : Sym2 (V × Finset V) | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ e = s(p, q) ∧
      ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w}.Finite := by
  refine ((P ×ˢ P).finite_toSet.image fun x => s(x.1, x.2)).subset ?_
  rintro _ ⟨p, hp, q, hq, -, rfl, -⟩
  exact ⟨(p, q), by simp [hp, hq], rfl⟩

/-- The empty collection of clusters has density 0. -/
@[simp]
theorem density_empty (G : SimpleGraph V) : density G ∅ = 0 := by
  simp [density]

/-- A new cluster `p` raises the density by at most the number of the clusters that it neighbors. -/
theorem density_insert_le [DecidableEq V] (G : SimpleGraph V) (p : V × Finset V)
    (P : Finset (V × Finset V)) :
    density G (insert p P) ≤
      density G P + {q | q ∈ P ∧ ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w}.ncard := by
  have hfin : {q | q ∈ P ∧ ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w}.Finite :=
    P.finite_toSet.subset fun q hq => hq.1
  refine le_trans (Set.ncard_le_ncard (t := {e | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ e = s(p, q) ∧
      ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w} ∪
    (fun q => s(p, q)) '' {q | q ∈ P ∧ ∃ u ∈ p.2, ∃ w ∈ q.2, G.Adj u w}) ?_
    ((finite_neighboringPairs G P).union (hfin.image _)))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_image_le hfin) _))
  rintro _ ⟨a, ha, b, hb, hab, rfl, u, hu, w, hw, huw⟩
  rcases Finset.mem_insert.1 ha with rfl | ha'
  · exact Or.inr ⟨b, ⟨(Finset.mem_insert.1 hb).resolve_left hab.symm, u, hu, w, hw, huw⟩, rfl⟩
  · rcases Finset.mem_insert.1 hb with rfl | hb'
    · exact Or.inr ⟨a, ⟨ha', w, hw, u, hu, huw.symm⟩, Sym2.eq_swap⟩
    · exact Or.inl ⟨a, ha', b, hb', hab, rfl, u, hu, w, hw, huw⟩

end Peleg1989
