module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Shortest-paths trees

A finite connected graph has a single-source shortest-paths spanning tree rooted at each of its
vertices. -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a connected graph, every vertex `v` other than the root `c` has a neighbor that is closer to
`c` by one. -/
theorem Connected.exists_adj_dist_add_one_eq (hG : G.Connected) {c v : V} (hv : v ≠ c) :
    ∃ w, G.Adj w v ∧ G.dist c w + 1 = G.dist c v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v c
  cases p with
  | nil => exact absurd rfl hv
  | @cons _ w _ h q =>
    refine ⟨w, h.symm, ?_⟩
    rw [Walk.length_cons] at hp
    have h₁ : G.dist w c ≤ q.length := dist_le q
    have h₂ : G.dist v c ≤ G.dist v w + G.dist w c := hG.dist_triangle
    rw [dist_eq_one_iff_adj.2 h] at h₂
    rw [G.dist_comm (u := c), G.dist_comm (u := c)]
    omega

/-- A finite connected graph has, for each vertex `c`, a spanning tree that preserves the distances
from `c`: a single-source shortest-paths tree rooted at `c`. -/
theorem Connected.exists_isTree_le_dist_eq [Finite V] (hG : G.Connected) (c : V) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, T.dist c v = G.dist c v := by
  have h : ∀ v, ∃ w, v ≠ c → G.Adj w v ∧ G.dist c w + 1 = G.dist c v := fun v => by
    by_cases hv : v = c
    · exact ⟨v, fun h => absurd hv h⟩
    · obtain ⟨w, hw⟩ := hG.exists_adj_dist_add_one_eq hv
      exact ⟨w, fun _ => hw⟩
  choose f hf using h
  let S : Set (Sym2 V) := (fun v => s(f v, v)) '' {c}ᶜ
  have hle : fromEdgeSet S ≤ G := by
    rw [fromEdgeSet_le]
    rintro _ ⟨⟨v, hv, rfl⟩, -⟩
    exact (hf v hv).1
  have hwalk : ∀ n v, G.dist c v = n → ∃ p : (fromEdgeSet S).Walk c v, p.length = n := by
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain rfl := hG.dist_eq_zero_iff.1 hv
      exact ⟨Walk.nil, rfl⟩
    | succ n ih =>
      intro v hv
      have hvc : v ≠ c := by
        rintro rfl
        simp at hv
      obtain ⟨hadj, hd⟩ := hf v hvc
      obtain ⟨p, hp⟩ := ih (f v) (by omega)
      have hT : (fromEdgeSet S).Adj (f v) v :=
        (fromEdgeSet_adj _).2 ⟨⟨v, hvc, rfl⟩, hadj.ne⟩
      exact ⟨p.concat hT, by rw [Walk.length_concat, hp]⟩
  have hconn : (fromEdgeSet S).Connected :=
    (connected_iff_exists_forall_reachable _).2
      ⟨c, fun v => let ⟨p, _⟩ := hwalk _ v rfl; ⟨p⟩⟩
  have hcard : (fromEdgeSet S).edgeSet.ncard + 1 ≤ Nat.card V := by
    have h₁ : (fromEdgeSet S).edgeSet.ncard ≤ S.ncard := by
      rw [edgeSet_fromEdgeSet]
      exact Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)
    have h₂ : S.ncard ≤ ({c}ᶜ : Set V).ncard := Set.ncard_image_le (Set.toFinite _)
    have h₃ := Set.ncard_add_ncard_compl ({c} : Set V)
    rw [Set.ncard_singleton] at h₃
    omega
  refine ⟨_, hle, isTree_iff_connected_and_card.2
    ⟨hconn, le_antisymm hcard hconn.card_vert_le_card_edgeSet_add_one⟩, fun v => ?_⟩
  obtain ⟨p, hp⟩ := hwalk _ v rfl
  exact le_antisymm (hp ▸ dist_le p) (Reachable.dist_anti hle ⟨p⟩)

end SimpleGraph
