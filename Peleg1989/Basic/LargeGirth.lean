module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Data.Set.Card

/-! # Dense graphs of large girth, by maximality

Adding an edge `uv` to a graph creates only cycles that consist of `uv` and of a path from `v` to
`u`, so the girth stays at least `g` when `u` and `v` are at distance at least `g - 1`
(`le_egirth_sup_edge`). For finite graphs this has the following consequences.

* Every graph of girth at least `g` is contained in a connected graph of girth at least `g`
  (`exists_connected_ge_le_egirth`).
* For all `D` and `k ≥ 1` there is a graph of girth at least `k + 2` and of maximum degree at most
  `D` whose vertices of degree less than `D` lie in one ball of radius `k`
  (`exists_le_egirth_degree_le`). Such a ball has at most `1 + D + ⋯ + D ^ k` vertices
  (`exists_card_le_of_edist_le`), which bounds the number of edges from below
  (`exists_connected_le_egirth_mul_card_le`).
-/

@[expose] public section

open Finset SimpleGraph

namespace Peleg1989

variable {V : Type*} {G : SimpleGraph V}

/-- If the edge `uv` is added to a graph of girth at least `g` in which `u` and `v` are at distance
at least `g - 1` (in particular when they are not joined by a path), the girth remains at least
`g`. -/
theorem le_egirth_sup_edge {g : ℕ∞} {u v : V} (hg : g ≤ G.egirth) (huv : g ≤ G.edist u v + 1) :
    g ≤ (G ⊔ edge u v).egirth := by
  classical
  rw [le_egirth]
  intro a c hc
  -- An edge of the sum that is not `uv` is an edge of `G`.
  have hmem : ∀ e ∈ (G ⊔ edge u v).edgeSet, e ≠ s(u, v) → e ∈ G.edgeSet := by
    intro e he hne
    rw [edgeSet_sup] at he
    exact he.resolve_right fun h ↦ hne (edgeSet_edge_subset h)
  by_cases he : s(u, v) ∈ c.edges
  · -- The cycle, read from `u` and in the direction of `v`, is the edge `uv` followed by a path.
    obtain ⟨c', hc', hlen, hsnd⟩ : ∃ c' : (G ⊔ edge u v).Walk u u,
        c'.IsCycle ∧ c'.length = c.length ∧ c'.snd = v := by
      have hu := c.fst_mem_support_of_mem_edges he
      have hr : (c.rotate u hu).IsCycle := hc.rotate hu
      have hadj : v ∈ (c.rotate u hu).toSubgraph.neighborSet u := by
        rw [Subgraph.mem_neighborSet, ← Subgraph.mem_edgeSet, Walk.mem_edges_toSubgraph]
        exact (c.rotate_edges u hu).mem_iff.2 he
      rw [hr.neighborSet_toSubgraph_endpoint] at hadj
      obtain h | h := hadj
      · exact ⟨_, hr, c.length_rotate u hu, h.symm⟩
      · refine ⟨_, hr.reverse, by simp, ?_⟩
        rw [Walk.snd_reverse]
        exact h.symm
    cases c' with
    | nil => exact absurd hc' Walk.not_isCycle_nil
    | cons h q =>
      rw [Walk.snd_cons] at hsnd
      subst hsnd
      rw [Walk.cons_isCycle_iff] at hc'
      let p := q.transfer G fun e he' ↦
        hmem e (q.edges_subset_edgeSet he') fun h ↦ hc'.2 (h ▸ he')
      have hp : p.reverse.length + 1 = c.length := by
        rw [Walk.length_reverse, Walk.length_transfer, ← hlen, Walk.length_cons]
      calc g ≤ G.edist u _ + 1 := huv
        _ ≤ p.reverse.length + 1 := by gcongr; exact edist_le _
        _ = c.length := by exact_mod_cast hp
  · have hc' : ∀ e ∈ c.edges, e ∈ G.edgeSet := fun e he' ↦
      hmem e (c.edges_subset_edgeSet he') fun h ↦ he (h ▸ he')
    simpa using hg.trans (hc.transfer hc').egirth_le_length

/-- Every finite graph of girth at least `g` on a nonempty vertex set is contained in a connected
graph of girth at least `g`: a maximal graph of girth at least `g` is connected, because an edge
between two components lies on no cycle. -/
theorem exists_connected_ge_le_egirth [Finite V] [Nonempty V] {g : ℕ∞} (hg : g ≤ G.egirth) :
    ∃ H : SimpleGraph V, G ≤ H ∧ H.Connected ∧ g ≤ H.egirth := by
  obtain ⟨H, hGH, hH⟩ := (Set.toFinite {H : SimpleGraph V | g ≤ H.egirth}).exists_le_maximal hg
  refine ⟨H, hGH, ⟨fun u v ↦ ?_⟩, hH.prop⟩
  by_contra huv
  have hne : u ≠ v := by rintro rfl; exact huv (Reachable.refl _)
  have hadj : ¬ H.Adj u v := fun h ↦ huv h.reachable
  refine (H.lt_sup_edge u v hne hadj).not_ge (hH.le_of_ge ?_ le_sup_left)
  exact le_egirth_sup_edge hH.prop (by simp [edist_eq_top_of_not_reachable huv])

/-- In a graph of maximum degree at most `D`, a ball of radius `k` has at most
`1 + D + ⋯ + D ^ k` vertices. -/
theorem exists_card_le_of_edist_le [G.LocallyFinite] {D : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (u : V) (k : ℕ) :
    ∃ S : Finset V, #S ≤ ∑ i ∈ range (k + 1), D ^ i ∧ ∀ v, G.edist u v ≤ k → v ∈ S := by
  classical
  -- The endpoints of the walks of length `i` from `u` are at most `D ^ i` in number.
  have hS : ∀ i : ℕ, ∃ S : Finset V, #S ≤ D ^ i ∧
      ∀ v, ∀ p : G.Walk v u, p.length = i → v ∈ S := by
    intro i
    induction i with
    | zero => exact ⟨{u}, by simp, fun v p hp ↦ by simp [Walk.eq_of_length_eq_zero hp]⟩
    | succ i ih =>
      obtain ⟨S, hS, hmem⟩ := ih
      refine ⟨S.biUnion (G.neighborFinset ·), ?_, ?_⟩
      · calc #(S.biUnion (G.neighborFinset ·)) ≤ #S * D :=
              card_biUnion_le_card_mul _ _ _ fun v _ ↦ hD v
          _ ≤ D ^ i * D := by gcongr
          _ = D ^ (i + 1) := (pow_succ D i).symm
      · intro v p hp
        cases p with
        | nil => simp at hp
        | cons h q =>
          rw [mem_biUnion]
          exact ⟨_, hmem _ q (by simpa using hp), by simpa using h.symm⟩
  choose S hS hmem using hS
  refine ⟨(range (k + 1)).biUnion S, card_biUnion_le.trans (sum_le_sum fun i _ ↦ hS i), ?_⟩
  intro v hv
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hv)
  rw [← hp, ENat.natCast_le_natCast] at hv
  rw [mem_biUnion]
  exact ⟨p.length, by rw [mem_range]; lia, hmem _ _ p.reverse p.length_reverse⟩

/-- For all `D` and `k ≥ 1` there is a graph on `V` of girth at least `k + 2` and of maximum degree
at most `D` in which every two vertices of degree less than `D` are at distance at most `k`: a
maximal graph with the first two properties, since two vertices of degree less than `D` at a larger
distance can be joined by an edge. -/
theorem exists_le_egirth_degree_le [Fintype V] (D : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj), ((k + 2 : ℕ) : ℕ∞) ≤ G.egirth ∧
      (∀ v, G.degree v ≤ D) ∧
      ∀ u v, G.degree u < D → G.degree v < D → G.edist u v ≤ k := by
  classical
  obtain ⟨G, hG⟩ := (Set.toFinite {G : SimpleGraph V |
    ((k + 2 : ℕ) : ℕ∞) ≤ G.egirth ∧ ∀ v, G.degree v ≤ D}).exists_maximal ⟨⊥, by simp, by simp⟩
  refine ⟨G, inferInstance, hG.prop.1, hG.prop.2, fun u v hu hv ↦ ?_⟩
  by_contra! huv
  have hne : u ≠ v := by rintro rfl; simp at huv
  have hadj : ¬ G.Adj u v := by
    intro h
    rw [edist_eq_one_iff_adj.2 h] at huv
    exact absurd huv (not_lt.2 (by exact_mod_cast hk))
  refine (G.lt_sup_edge u v hne hadj).not_ge (hG.le_of_ge ⟨?_, fun w ↦ ?_⟩ le_sup_left)
  · refine le_egirth_sup_edge hG.prop.1 ?_
    have h := Order.add_one_le_of_lt huv
    calc ((k + 2 : ℕ) : ℕ∞) = (k + 1 : ℕ∞) + 1 := by
          push_cast; rw [add_assoc, one_add_one_eq_two]
      _ ≤ G.edist u v + 1 := by gcongr
  · -- Only the degrees of `u` and `v` increase, by one.
    have hdeg : (G ⊔ edge u v).neighborFinset w ⊆
        G.neighborFinset w ∪ (if w = u then {v} else if w = v then {u} else ∅) := by
      intro x hx
      rw [mem_neighborFinset, sup_adj, edge_adj] at hx
      rw [mem_union, mem_neighborFinset]
      grind
    have hw := hG.prop.2 w
    have hcard := (card_le_card hdeg).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
    have hle : G.degree w + #(if w = u then {v} else if w = v then {u} else ∅) ≤ D := by
      split_ifs with h1 h2
      · subst h1; simpa using hu
      · subst h2; simpa using hv
      · simpa using hw
    convert hcard.trans hle

/-- For all `D` and `k ≥ 1` there is a connected graph on the nonempty finite vertex set `V` of
girth at least `k + 2` whose number `m` of edges satisfies
`D |V| ≤ 2 m + D (1 + D + ⋯ + D ^ k)`. -/
theorem exists_connected_le_egirth_mul_card_le [Fintype V] [Nonempty V] (D : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ G : SimpleGraph V, G.Connected ∧ ((k + 2 : ℕ) : ℕ∞) ≤ G.egirth ∧
      D * Fintype.card V ≤ 2 * G.edgeSet.ncard + D * ∑ i ∈ range (k + 1), D ^ i := by
  classical
  obtain ⟨G, _, hgirth, hdeg, hdist⟩ := exists_le_egirth_degree_le (V := V) D hk
  obtain ⟨H, hGH, hconn, hH⟩ := exists_connected_ge_le_egirth hgirth
  refine ⟨H, hconn, hH, ?_⟩
  -- The vertices of degree less than `D` lie in a ball of radius `k`.
  have hL : #{v | G.degree v < D} ≤ ∑ i ∈ range (k + 1), D ^ i := by
    obtain h | ⟨u, hu⟩ := ({v | G.degree v < D} : Finset V).eq_empty_or_nonempty
    · simp [h]
    · obtain ⟨S, hS, hmem⟩ := exists_card_le_of_edist_le hdeg u k
      refine (card_le_card fun v hv ↦ hmem v ?_).trans hS
      rw [mem_filter_univ] at hu hv
      exact hdist u v hu hv
  -- The other vertices have degree `D`.
  have hsum : D * Fintype.card V ≤ 2 * #G.edgeFinset + D * #{v | G.degree v < D} := by
    rw [← sum_degrees_eq_twice_card_edges, card_filter, mul_sum, ← sum_add_distrib, mul_comm,
      ← smul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun v _ ↦ ?_
    split_ifs with h
    · simp
    · simpa using h
  have hcard : #G.edgeFinset ≤ H.edgeSet.ncard := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
    exact Set.ncard_le_ncard (edgeSet_mono hGH)
  calc D * Fintype.card V ≤ 2 * #G.edgeFinset + D * #{v | G.degree v < D} := hsum
    _ ≤ 2 * H.edgeSet.ncard + D * ∑ i ∈ range (k + 1), D ^ i := by gcongr

end Peleg1989
