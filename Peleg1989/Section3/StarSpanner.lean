module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Set.Card.Arithmetic
public import Peleg1989.Basic.Chordal.Simplicial
public import Peleg1989.External.Golumbic1980.Chordal
public import Peleg1989.Section2.Spanner

/-! # Section 3: facts on chordal graphs, star spanners and 2-spanners -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-! ### Chordal graphs -/

/-- **Section 3, split graphs** (`text:3-split`). Every split graph is chordal. -/
theorem isChordal_of_isSplit {G : SimpleGraph V} (hG : IsSplit G) : IsChordal G :=
  External.Golumbic1980.isChordal_of_isSplit hG

/-- An edge between the ends of a path of length at least 2 closes a cycle, so the girth is at most
the length of the path plus one. -/
private theorem girth_le_length_add_one {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hl : 2 ≤ p.length) (h : G.Adj v u) : G.girth ≤ p.length + 1 := by
  have hc : (SimpleGraph.Walk.cons h p).IsCycle := by
    refine SimpleGraph.Walk.cons_isCycle_iff _ _ |>.2 ⟨hp, fun he => ?_⟩
    rw [Sym2.eq_swap] at he
    have := hp.length_eq_one_of_mem_edges he
    omega
  simpa using hc.girth_le_length

/-- A shortest cycle is induced, when its length is at least 4: a chord would close a shorter
cycle with a part of it. -/
theorem nonempty_embedding_cycleGraph_girth {G : SimpleGraph V} (hG : 4 ≤ G.girth) :
    Nonempty (SimpleGraph.cycleGraph G.girth ↪g G) := by
  have hac : ¬ G.IsAcyclic := fun h => by
    rw [SimpleGraph.girth_eq_zero.2 h] at hG
    omega
  obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.2 hac
  have chord : ∀ i j, i < j → j < w.length → G.Adj (w.getVert i) (w.getVert j) →
      j = i + 1 ∨ (i = 0 ∧ j + 1 = w.length) := by
    intro i j hij hj h
    by_contra hne
    have hp : ((w.take j).drop i).IsPath := (hw.isPath_take hj).drop i
    have hl : ((w.take j).drop i).length = j - i := by
      rw [SimpleGraph.Walk.drop_length, SimpleGraph.Walk.take_length]
      omega
    have hs : (w.take j).getVert i = w.getVert i := by
      rw [SimpleGraph.Walk.take_getVert, min_eq_right hij.le]
    have := girth_le_length_add_one hp (by omega) (hs ▸ h.symm)
    omega
  have cyc : ∀ i j, i < j → j < w.length →
      (G.Adj (w.getVert i) (w.getVert j) ↔ j = i + 1 ∨ (i = 0 ∧ j + 1 = w.length)) := by
    refine fun i j hij hj => ⟨chord i j hij hj, ?_⟩
    rintro (rfl | ⟨rfl, h⟩)
    · exact w.adj_getVert_succ (by omega)
    · have h' := w.adj_getVert_succ (i := j) hj
      rw [h, SimpleGraph.Walk.getVert_length] at h'
      rw [SimpleGraph.Walk.getVert_zero]
      exact h'.symm
  rw [hlen]
  refine ⟨⟨⟨fun i => w.getVert i, fun i j hij => ?_⟩, fun {i j} => ?_⟩⟩
  · exact Fin.ext (hw.getVert_injOn' i.2 j.2 hij)
  · have hi := i.2
    have hj := j.2
    rw [SimpleGraph.cycleGraph_adj']
    change G.Adj (w.getVert i) (w.getVert j) ↔ _
    rcases lt_trichotomy i j with h | h | h
    · rw [cyc i j h hj, Fin.coe_sub_iff_lt.2 h, Fin.coe_sub_iff_le.2 h.le]
      omega
    · subst h
      simp only [SimpleGraph.irrefl, false_iff, Fin.coe_sub_iff_le.2 le_rfl]
      omega
    · rw [G.adj_comm, cyc j i h hi, Fin.coe_sub_iff_lt.2 h, Fin.coe_sub_iff_le.2 h.le]
      omega

/-- **Section 3, the girth of chordal graphs** (`text:3-girth`). Every connected chordal graph is
either a tree or has girth 3. -/
theorem isTree_or_egirth_eq_three {G : SimpleGraph V} (hc : G.Connected) (hG : IsChordal G) :
    G.IsTree ∨ G.egirth = 3 := by
  by_cases hac : G.IsAcyclic
  · exact .inl ⟨hc, hac⟩
  · right
    have h3 : G.girth = 3 := by
      refine le_antisymm ?_ (SimpleGraph.three_le_girth hac)
      by_contra h
      exact (hG G.girth (by omega)).false (nonempty_embedding_cycleGraph_girth (by omega)).some
    obtain ⟨a, w, hw, hlen⟩ := SimpleGraph.exists_girth_eq_length.2 hac
    refine le_antisymm (hw.egirth_le_length.trans ?_) SimpleGraph.three_le_egirth
    rw [← hlen, h3]
    rfl

/-- **Section 3, induced subgraphs** (`text:3-induced`). Any induced subgraph of a chordal graph is
also chordal. -/
theorem IsChordal.induce {G : SimpleGraph V} (hG : IsChordal G) (s : Set V) :
    IsChordal (G.induce s) :=
  isChordal_induce hG s

/-! ### Star spanners -/

/-- The star spanner of `G` that a selection of a vertex `v_K` in every maximal clique `K` of `G`
determines: its edges are those of `E' = ⋃ E_K`, with `E_K = {(v_K, u) | u ∈ K, u ≠ v_K}`. -/
def starSpanner (G : SimpleGraph V) (c : MaxClique G → V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | ∃ K : MaxClique G, ∃ u ∈ K.1, u ≠ c K ∧ e = s(c K, u)}

/-- Two vertices of a star with center `c` are joined by a path of at most 2 of its edges. -/
theorem exists_walk_length_le_two_of_star {H : SimpleGraph V} {C : Set V} {c u v : V}
    (hH : ∀ w ∈ C, w ≠ c → H.Adj c w) (hu : u ∈ C) (hv : v ∈ C) :
    ∃ p : H.Walk u v, p.length ≤ 2 := by
  by_cases huc : u = c
  · subst huc
    by_cases hvu : v = u
    · subst hvu
      exact ⟨.nil, by simp⟩
    · exact ⟨(hH v hv hvu).toWalk, by simp⟩
  · by_cases hvc : v = c
    · subst hvc
      exact ⟨(hH u hu huc).symm.toWalk, by simp⟩
    · exact ⟨.cons (hH u hu huc).symm (hH v hv hvc).toWalk, by simp⟩

/-- In a finite graph every clique is contained in a maximal clique. -/
private theorem exists_maxClique_of_isClique [Finite V] {G : SimpleGraph V} {s : Set V}
    (hs : G.IsClique s) : ∃ K : MaxClique G, s ⊆ K.1 := by
  obtain ⟨K, hsK, hK⟩ := (Set.toFinite {K : Set V | G.IsClique K}).exists_le_maximal hs
  exact ⟨⟨K, hK⟩, hsK⟩

/-- A star spanner is a subgraph. -/
theorem starSpanner_le {G : SimpleGraph V} {c : MaxClique G → V} (hc : ∀ K, c K ∈ K.1) :
    starSpanner G c ≤ G := by
  intro u v h
  obtain ⟨⟨K, w, hw, hwc, he⟩, -⟩ := (SimpleGraph.fromEdgeSet_adj _).1 h
  have hadj : G.Adj (c K) w := K.2.prop (hc K) hw hwc.symm
  rw [← SimpleGraph.mem_edgeSet] at hadj ⊢
  rwa [he]

/-- **Lemma 3.1** (`lem:3.1`). Every star spanner `G' = (V, E')` for `G` is a 2-spanner. -/
theorem lemma3_1 [Finite V] {G : SimpleGraph V} {c : MaxClique G → V} (hc : ∀ K, c K ∈ K.1) :
    IsSpanner G (starSpanner G c) 2 := by
  refine (isSpanner_iff_walk (starSpanner_le hc) 2).2 fun u v huv => ?_
  -- The edge `(u, v)` belongs to some maximal clique `K`.
  obtain ⟨K, hK⟩ := exists_maxClique_of_isClique (SimpleGraph.isClique_pair.2 fun _ => huv)
  obtain ⟨p, hp⟩ := exists_walk_length_le_two_of_star (H := starSpanner G c) (C := K.1) (c := c K)
    (fun w hw hwc => (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨K, w, hw, hwc, rfl⟩, hwc.symm⟩)
    (hK (Set.mem_insert u {v})) (hK (Set.mem_insert_of_mem u rfl))
  exact ⟨p, by exact_mod_cast hp⟩

/-! ### The selection of the centers -/

/-- The edges `⋃ E_K` of the stars of the cliques `K ∈ S`. -/
private def starEdges {G : SimpleGraph V} (c : MaxClique G → V) (S : Finset (MaxClique G)) :
    Set (Sym2 V) :=
  {e | ∃ K ∈ S, ∃ u ∈ K.1, u ≠ c K ∧ e = s(c K, u)}

/-- The number of elements of a set in a finite type, with a filter. -/
private theorem ncard_eq_card_filter [Fintype V] (K : Set V) [DecidablePred (· ∈ K)] :
    K.ncard = (Finset.univ.filter (· ∈ K)).card := by
  rw [← Set.ncard_coe_finset]
  simp

/-- The second phase of the selection: when every vertex `v` is in at most `s` of the cliques of
`S`, that is `f(v, S) ≤ s`, any selection of the vertices `v_K` gives at most `∑ (|K| - 1) ≤ ∑ f(v,
S) ≤ n s` edges. -/
private theorem ncard_starEdges_le_of_forall [Fintype V] {G : SimpleGraph V}
    (c : MaxClique G → V) (S : Finset (MaxClique G)) {s : ℝ}
    [∀ v : V, DecidablePred fun K : MaxClique G => v ∈ K.1]
    (h : ∀ v : V, ((S.filter fun K => v ∈ K.1).card : ℝ) ≤ s) :
    ((starEdges c S).ncard : ℝ) ≤ Fintype.card V * s := by
  classical
  have h₁ : starEdges c S ⊆ ⋃ K ∈ S, (fun u => s(c K, u)) '' (K.1 \ {c K}) := by
    rintro e ⟨K, hK, u, hu, huc, rfl⟩
    exact Set.mem_biUnion hK ⟨u, ⟨hu, huc⟩, rfl⟩
  have h₂ : (starEdges c S).ncard ≤ ∑ K ∈ S, K.1.ncard := by
    refine (Set.ncard_le_ncard h₁).trans ((S.set_ncard_biUnion_le _).trans ?_)
    exact Finset.sum_le_sum fun K _ =>
      (Set.ncard_image_le).trans (Set.ncard_le_ncard Set.sdiff_subset)
  have h₃ : ∑ K ∈ S, K.1.ncard = ∑ v : V, (S.filter fun K => v ∈ K.1).card := by
    simp only [ncard_eq_card_filter]
    exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := S) (t := Finset.univ) (fun (K : MaxClique G) (v : V) => v ∈ K.1)
  calc ((starEdges c S).ncard : ℝ) ≤ ∑ v : V, ((S.filter fun K => v ∈ K.1).card : ℝ) := by
        rw [h₃] at h₂
        exact_mod_cast h₂
    _ ≤ ∑ _v : V, s := Finset.sum_le_sum fun v _ => h v
    _ = Fintype.card V * s := by simp

/-- The two phases of the selection, for the set `S` of the cliques that remain and a threshold `s`.
As long as a vertex `v` is in at least `s` cliques of `S`, it is selected as the center of all of
them, which adds at most `n` edges and removes at least `s` cliques from `S`: at most `|S| / s`
iterations. After that every selection adds at most `n s` edges. -/
private theorem exists_ncard_starEdges_le [Fintype V] {G : SimpleGraph V}
    {c₀ : MaxClique G → V} (hc₀ : ∀ K, c₀ K ∈ K.1) {s : ℝ} (hs : 0 < s)
    (S : Finset (MaxClique G)) :
    ∃ c : MaxClique G → V, (∀ K, c K ∈ K.1) ∧
      ((starEdges c S).ncard : ℝ) ≤ S.card / s * Fintype.card V + Fintype.card V * s := by
  classical
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases h : ∃ v : V, s ≤ (S.filter fun K => v ∈ K.1).card
    · -- An iteration of the first phase.
      obtain ⟨v, hv⟩ := h
      have hpos : 0 < (S.filter fun K => v ∈ K.1).card := by exact_mod_cast hs.trans_le hv
      have hcard := S.card_filter_add_card_filter_not (fun K => v ∈ K.1)
      have hss : (S.filter fun K => v ∉ K.1) ⊂ S := by
        refine (Finset.filter_subset _ _).ssubset_of_ne fun heq => ?_
        rw [heq] at hcard
        omega
      obtain ⟨c, hc, hle⟩ := ih _ hss
      refine ⟨fun K => if v ∈ K.1 then v else c K, fun K => ?_, ?_⟩
      · dsimp only
        split_ifs with hK
        exacts [hK, hc K]
      have hsub : starEdges (fun K => if v ∈ K.1 then v else c K) S ⊆
          starEdges c (S.filter fun K => v ∉ K.1) ∪ (fun u => s(v, u)) '' Set.univ := by
        rintro e ⟨K, hK, u, hu, huc, rfl⟩
        by_cases hvK : v ∈ K.1
        · right
          simp [hvK]
        · left
          simp only [hvK, ite_false] at huc ⊢
          exact ⟨K, by simp [hK, hvK], u, hu, huc, rfl⟩
      have h₁ : ((starEdges (fun K => if v ∈ K.1 then v else c K) S).ncard : ℝ) ≤
          (starEdges c (S.filter fun K => v ∉ K.1)).ncard + Fintype.card V := by
        have := (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans
          (Nat.add_le_add_left Set.ncard_image_le _))
        rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
        exact_mod_cast this
      have h₂ : ((S.filter fun K => v ∉ K.1).card : ℝ) / s + 1 ≤ S.card / s := by
        rw [div_add_one hs.ne', div_le_div_iff_of_pos_right hs, ← hcard]
        push_cast
        linarith
      have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (Fintype.card V))
      linarith
    · -- The second phase.
      push Not at h
      refine ⟨c₀, hc₀, (ncard_starEdges_le_of_forall c₀ S fun v => (h v).le).trans ?_⟩
      have : 0 ≤ (S.card : ℝ) / s * Fintype.card V := by positivity
      linarith

/-- A maximal clique of a graph with at least one vertex is not empty. -/
private theorem maxClique_nonempty [Nonempty V] {G : SimpleGraph V} (K : MaxClique G) :
    K.1.Nonempty := by
  rw [← Set.ne_empty_iff_nonempty]
  intro h
  obtain ⟨v⟩ := ‹Nonempty V›
  have := K.2.le_of_ge (y := {v}) (SimpleGraph.isClique_singleton v) (by simp [h]) rfl
  simp [h] at this

/-- `n^{1.5} = n √n`. -/
theorem natCast_rpow_three_halves (n : ℕ) : (n : ℝ) ^ (1.5 : ℝ) = n * √n := by
  rw [show (1.5 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add_of_nonneg n.cast_nonneg (by norm_num)
    (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

/-- The construction of the proof of Theorem 3.2: an `n`-vertex chordal graph has a star spanner
with at most `2 n^{1.5}` edges. -/
theorem exists_starSpanner_ncard_le [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : IsChordal G) : ∃ c : MaxClique G → V, (∀ K, c K ∈ K.1) ∧
      ((starSpanner G c).edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) ^ (1.5 : ℝ) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite (MaxClique G)
  have hn : (0 : ℝ) < Nat.card V := by exact_mod_cast Nat.card_pos
  obtain ⟨c, hc, hle⟩ := exists_ncard_starEdges_le (G := G)
    (c₀ := fun K => (maxClique_nonempty K).some) (fun K => (maxClique_nonempty K).some_mem)
    (Real.sqrt_pos.2 hn) Finset.univ
  refine ⟨c, hc, ?_⟩
  have hsub : (starSpanner G c).edgeSet ⊆ starEdges c Finset.univ := by
    rw [starSpanner, SimpleGraph.edgeSet_fromEdgeSet]
    rintro e ⟨⟨K, u, hu, huc, rfl⟩, -⟩
    exact ⟨K, Finset.mem_univ _, u, hu, huc, rfl⟩
  -- `G` has at most `n` maximal cliques.
  have hK : ((Finset.univ : Finset (MaxClique G)).card : ℝ) ≤ Nat.card V := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact_mod_cast External.Golumbic1980.card_maxClique_le hG
  have hdiv : ((Finset.univ : Finset (MaxClique G)).card : ℝ) / √(Nat.card V) ≤
      √(Nat.card V) := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 hn), Real.mul_self_sqrt hn.le]
    exact hK
  rw [natCast_rpow_three_halves]
  rw [← Nat.card_eq_fintype_card] at hle
  calc ((starSpanner G c).edgeSet.ncard : ℝ) ≤ (starEdges c Finset.univ).ncard := by
        exact_mod_cast Set.ncard_le_ncard hsub
    _ ≤ _ := hle
    _ ≤ √(Nat.card V) * Nat.card V + Nat.card V * √(Nat.card V) := by gcongr
    _ = 2 * (Nat.card V * √(Nat.card V)) := by ring

/-- **Theorem 3.2** (`thm:3.2`). For every `n`-vertex chordal graph `G = (V, E)` there is a
2-spanner `G' = (V, E')` with `O(n^{1.5})` edges. The constant of the `O` is 2. -/
theorem theorem3_2 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 2 ∧
      (G'.edgeSet.ncard : ℝ) ≤ 2 * (Nat.card V : ℝ) ^ (1.5 : ℝ) := by
  cases isEmpty_or_nonempty V
  · refine ⟨G, isSpanner_self G (by norm_num), ?_⟩
    rw [Set.eq_empty_of_isEmpty G.edgeSet, Set.ncard_empty, Nat.cast_zero]
    positivity
  · obtain ⟨c, hc, hle⟩ := exists_starSpanner_ncard_le hG
    exact ⟨starSpanner G c, lemma3_1 hc, hle⟩

end Peleg1989
