module

public import Peleg1989.Basic.Chordal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-! # Induced cycles and chordal graphs

Induced cycles of a graph `G` appear as embeddings of the cycle graphs, as cyclic sequences of
vertices, and as chordless closed walks. This file relates the three forms and gives the induced
cycle that a vertex `u` closes with a shortest path between two of its neighbors, when `u` is
adjacent to no other vertex of the path. -/

@[expose] public section

namespace Peleg1989

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-! ### Adjacency in the cycle graphs -/

/-- Two vertices `i < j` of the cycle on `0, …, n - 1` are adjacent when they are consecutive or
when they are the two ends `0` and `n - 1`. -/
theorem cycleGraph_adj_iff_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (cycleGraph n).Adj i j ↔ (j : ℕ) = i + 1 ∨ ((i : ℕ) = 0 ∧ (j : ℕ) = n - 1) := by
  have hi := i.2
  have hj := j.2
  have hij' : (i : ℕ) < j := hij
  rw [cycleGraph_adj', Fin.coe_sub_iff_lt.mpr hij, Fin.sub_val_of_le hij.le]
  omega

/-- Every vertex of a cycle of length at least 4 has two distinct neighbors that are not adjacent
to each other. -/
theorem exists_adj_adj_not_adj_cycleGraph {n : ℕ} (hn : 4 ≤ n) (i : Fin n) :
    ∃ j k, (cycleGraph n).Adj i j ∧ (cycleGraph n).Adj i k ∧ j ≠ k ∧ ¬(cycleGraph n).Adj j k := by
  have hi := i.2
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · refine ⟨⟨1, by omega⟩, ⟨n - 1, by omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp [h0])]
      simp [h0]
    · rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
      simp [h0]
    · simp only [ne_eq, Fin.mk.injEq]; omega
    · rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
      simp only; omega
  · rcases Nat.lt_or_ge (i + 1) n with h1 | h1
    · refine ⟨⟨i - 1, by omega⟩, ⟨i + 1, h1⟩, ?_, ?_, ?_, ?_⟩
      · refine Adj.symm ?_
        rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
        simp only; omega
      · rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
        simp
      · simp only [ne_eq, Fin.mk.injEq]; omega
      · rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
        simp only; omega
    · refine ⟨⟨0, by omega⟩, ⟨i - 1, by omega⟩, ?_, ?_, ?_, ?_⟩
      · refine Adj.symm ?_
        rw [cycleGraph_adj_iff_of_lt (Fin.lt_def.mpr h0)]
        simp only [true_and]; omega
      · refine Adj.symm ?_
        rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
        simp only; omega
      · simp only [ne_eq, Fin.mk.injEq]; omega
      · rw [cycleGraph_adj_iff_of_lt (by rw [Fin.lt_def]; simp only; omega)]
        simp only; omega

/-! ### Chordality by cyclic sequences and by closed walks -/

/-- A graph is chordal exactly when it has no cyclic sequence `a 0, …, a (n - 1)` of `n ≥ 4`
distinct vertices whose only adjacent pairs are the consecutive ones and the pair of the two ends
`a 0` and `a (n - 1)`. -/
theorem isChordal_iff_forall_seq :
    IsChordal G ↔ ∀ n, 4 ≤ n → ∀ a : ℕ → V, ¬ ∀ i j, i < j → j < n →
      a i ≠ a j ∧ (G.Adj (a i) (a j) ↔ j = i + 1 ∨ (i = 0 ∧ j = n - 1)) := by
  refine ⟨fun hG n hn a ha => ?_, fun h n hn => ⟨fun f => ?_⟩⟩
  · have hinj : Function.Injective fun i : Fin n => a i := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (ha i j hlt j.2).1 hij
      · exact (ha j i hlt i.2).1 hij.symm
    refine (hG n hn).false ⟨⟨fun i => a i, hinj⟩, fun {i j} => ?_⟩
    change G.Adj (a i) (a j) ↔ (cycleGraph n).Adj i j
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · rw [(ha i j hlt j.2).2, cycleGraph_adj_iff_of_lt hlt]
    · simp
    · rw [G.adj_comm, (cycleGraph n).adj_comm, (ha j i hlt i.2).2, cycleGraph_adj_iff_of_lt hlt]
  · have h0 : 0 < n := by omega
    refine h n hn (fun i => if hi : i < n then f ⟨i, hi⟩ else f ⟨0, h0⟩) fun i j hij hj => ?_
    have hi : i < n := hij.trans hj
    have hlt : (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ := hij
    simp only [hi, hj, dite_true]
    exact ⟨fun h => hlt.ne (f.injective h), by rw [f.map_adj_iff, cycleGraph_adj_iff_of_lt hlt]⟩

/-- A graph is chordal exactly when every cycle of length at least 4, as a closed walk, has a
chord. -/
theorem isChordal_iff_forall_not_isChordless :
    IsChordal G ↔ ∀ ⦃v : V⦄ (p : G.Walk v v), p.IsCycle → 4 ≤ p.length → ¬p.IsChordless := by
  refine ⟨fun hG v p hp hlen hc => ?_, fun h n hn => ⟨fun f => ?_⟩⟩
  · refine isChordal_iff_forall_seq.mp hG p.length hlen p.getVert fun i j hij hj => ?_
    refine ⟨fun h => hij.ne (hp.getVert_injOn' (by grind) (by grind) h), fun hadj => ?_, ?_⟩
    · obtain ⟨k, hk, hk'⟩ := (Walk.mk_mem_edges_iff_exists _).mp
        (hc.mem_edges (p.getVert_mem_support i) (p.getVert_mem_support j) hadj)
      have hinj : ∀ a b, a < p.length → b < p.length → p.getVert a = p.getVert b → a = b :=
        fun a b ha hb h => hp.getVert_injOn' ha hb h
      -- The vertex after `k` is `k + 1`, or the vertex `0` when `k` is the last one.
      have hnext : ∀ b, b < p.length → p.getVert (k + 1) = p.getVert b →
          b = k + 1 ∨ (b = 0 ∧ k = p.length - 1) := by
        intro b hb h
        rcases Nat.lt_or_ge (k + 1) p.length with hk1 | hk1
        · exact Or.inl (hinj _ _ hk1 hb h).symm
        · rw [p.getVert_of_length_le hk1] at h
          exact Or.inr ⟨(hinj _ _ (by omega) hb (p.getVert_zero.trans h)).symm, by omega⟩
      rcases Sym2.eq_iff.mp hk' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hinj _ _ hk (by omega) h1
        have := hnext j hj h2
        omega
      · have := hinj _ _ hk hj h1
        have := hnext i (by omega) h2
        omega
    · rintro (rfl | ⟨rfl, rfl⟩)
      · exact p.adj_getVert_succ (by omega)
      · rw [p.getVert_zero]
        exact (p.adj_penultimate hp.not_nil).symm
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    refine h ((cycleGraph.cycle m).map f.toHom) (cycleGraph.isCycle_cycle.map f.injective)
      (by simpa using hn) (Walk.IsChordless.map f ?_)
    rw [Walk.isChordless_iff_forall_mem_edges]
    -- The closed walk visits the vertices `0, m + 2, m + 1, …, 1, 0` in this order.
    have key : ∀ i j : Fin (m + 3), i < j → (cycleGraph (m + 3)).Adj i j →
        s(i, j) ∈ (cycleGraph.cycle m).edges := by
      intro i j hij hadj
      have hij' : (i : ℕ) < j := hij
      rw [Walk.mk_mem_edges_iff_exists, cycleGraph.length_cycle]
      rcases (cycleGraph_adj_iff_of_lt hij).mp hadj with h1 | ⟨h1, h2⟩
      · refine ⟨m + 3 - j, by omega, Sym2.eq_iff.mpr (Or.inr ⟨?_, ?_⟩)⟩
        · rw [cycleGraph.getVert_cycle (by omega), Fin.ext_iff]
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [cycleGraph.getVert_cycle (by omega), Fin.ext_iff]
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
      · refine ⟨0, by omega, Sym2.eq_iff.mpr (Or.inl ⟨?_, ?_⟩)⟩
        · rw [Walk.getVert_zero, Fin.ext_iff, h1, Fin.val_zero]
        · rw [cycleGraph.getVert_cycle (by omega), Fin.ext_iff]
          simp only
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
    intro i j _ _ hadj
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact key i j hij hadj
    · exact absurd rfl hadj.ne
    · rw [Sym2.eq_swap]
      exact key j i hij hadj.symm

/-! ### Shortest paths and the cycles that they close -/

/-- A shortest path from `x` to `y`, as the sequence `a 0, …, a n` of its vertices: they are
distinct, and only consecutive ones are adjacent. -/
theorem _root_.SimpleGraph.Reachable.exists_induced_path {x y : V} (h : G.Reachable x y) :
    ∃ (n : ℕ) (a : ℕ → V), a 0 = x ∧ a n = y ∧
      ∀ i j, i < j → j ≤ n → a i ≠ a j ∧ (G.Adj (a i) (a j) ↔ j = i + 1) := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  have key : ∀ i j, i < j → j ≤ p.length → ∀ q : G.Walk (p.getVert i) (p.getVert j),
      j - i ≤ q.length := by
    intro i j hij hj q
    have hle := dist_le (((p.take i).append q).append (p.drop j))
    simp only [Walk.length_append, Walk.take_length, Walk.drop_length] at hle
    omega
  refine ⟨p.length, p.getVert, p.getVert_zero, p.getVert_length, fun i j hij hj => ⟨fun h => ?_,
    fun hadj => ?_, ?_⟩⟩
  · have := key i j hij hj (Walk.nil.copy rfl h)
    simp only [Walk.length_copy, Walk.length_nil] at this
    omega
  · have := key i j hij hj hadj.toWalk
    simp only [Walk.length_cons, Walk.length_nil] at this
    omega
  · rintro rfl
    exact p.adj_getVert_succ (by omega)

/-- Let `x` and `y` be two neighbors of a vertex `u` that are joined by a path whose other vertices
are in a set `A` that contains neither `u` nor a neighbor of `u`. In a chordal graph, `x` and `y`
are equal or adjacent: otherwise a shortest such path forms, with `u`, an induced cycle of length at
least 4. -/
theorem IsChordal.eq_or_adj_of_reachable (hG : IsChordal G) {A : Set V} {u x y : V}
    (hux : G.Adj u x) (huy : G.Adj u y) (hA : ∀ z ∈ A, z ≠ u ∧ ¬G.Adj u z)
    (h : (G.induce (A ∪ {x, y})).Reachable ⟨x, by simp⟩ ⟨y, by simp⟩) : x = y ∨ G.Adj x y := by
  by_contra! hxy
  obtain ⟨n, a, h0, hn, ha⟩ := h.exists_induced_path
  have hmem : ∀ i, i ≤ n → i ≠ 0 → i ≠ n → (a i : V) ∈ A := by
    intro i hi hi0 hin
    rcases (a i).2 with h | h | h
    · exact h
    · exact absurd (Subtype.ext (h0 ▸ h.symm)) (ha 0 i (by omega) hi).1
    · exact absurd (Subtype.ext (hn ▸ h)) (ha i n (by omega) le_rfl).1
  have hn2 : 2 ≤ n := by
    by_contra! hlt
    obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    · exact hxy.1 (congrArg Subtype.val (h0.symm.trans hn))
    · have := ((ha 0 1 (by omega) le_rfl).2).2 rfl
      rw [h0, hn] at this
      exact hxy.2 this
  refine isChordal_iff_forall_seq.mp hG (n + 2) (by omega)
    (fun i => if i = 0 then u else a (i - 1)) fun i j hij hj => ?_
  have hj0 : j ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp only [ite_true, ite_eq_right hj0]
    by_cases h1 : j = 1
    · subst h1
      simp [h0, hux, hux.ne]
    by_cases h2 : j = n + 1
    · subst h2
      simp [hn, huy, huy.ne]
    · obtain ⟨h3, h4⟩ := hA _ (hmem (j - 1) (by omega) (by omega) (by omega))
      exact ⟨h3.symm, iff_of_false h4 (by omega)⟩
  · obtain ⟨h3, h4⟩ := ha (i - 1) (j - 1) (by omega) (by omega)
    simp only [ite_eq_right hj0, ite_eq_right (show i ≠ 0 by omega)]
    refine ⟨fun h => h3 (Subtype.ext h), ?_⟩
    rw [comap_adj] at h4
    refine h4.trans ?_
    omega

end Peleg1989
