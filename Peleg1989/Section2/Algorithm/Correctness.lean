module

public import Peleg1989.Basic.ClusterPartition
public import Peleg1989.Basic.PolyTime
public import Peleg1989.Section2.Algorithm.Clusters
public import Peleg1989.Section2.Spanner

/-! # The algorithm constructs partitions and spanners

The proofs of Lemma 2.3 and Theorem 2.4 for the output of the algorithm, for any graph and any test
`|B_{j+1}| ≤ k |B_j|` with a real number `k ≥ 1`. The radius of every cluster is a number `j` with
`k ^ j ≤ n`, and also `j < n`. When all such numbers are at most `r`:

* the clusters are an `r`-partition of density at most `(k - 1) n`
  (`Peleg1989.BallGrowing.isClusterPartition_clusters`,
  `Peleg1989.BallGrowing.density_clusters_le`);
* the trees of the clusters and one edge between each two neighboring clusters are a
  `(4 r + 1)`-spanner with at most `k n` edges
  (`Peleg1989.BallGrowing.isSpanner_spannerEdges`,
  `Peleg1989.BallGrowing.ncard_spannerEdges_le`). -/

@[expose] public section

namespace Peleg1989.BallGrowing

variable {x : GraphData} {stop : ℕ → ℕ → Bool} {k r : ℝ} {C D : ℕ × List (ℕ × ℕ)}

/-- The adjacency test of the algorithm is the adjacency of the graph. -/
theorem graph_adj_iff_adj {u v : {v // v ∈ x.1}} : (graph x).Adj u v ↔ adj x.2 u v = true := by
  rw [graph_adj, adj_iff]

/-- Each pair of a cluster is a loop or an edge of the graph. -/
theorem eq_or_adj_of_mem_clusters (hstop : ∀ m, stop m m = true) (hC : C ∈ clusters x stop)
    {u v : ℕ} (h : (u, v) ∈ C.2) : u = v ∨ adj x.2 u v = true := by
  obtain ⟨R, -, -, -, j, hj, -⟩ := (isCarving_clusters x hstop).exists_isCluster hC
  rw [hj] at h
  obtain ⟨rfl, rfl⟩ | h := eq_or_adj_of_mem_ball h
  · exact Or.inl rfl
  · exact Or.inr h.1

/-- The vertices of the clusters are vertices of the graph. -/
theorem mem_of_mem_clusters (hstop : ∀ m, stop m m = true) (hC : C ∈ clusters x stop)
    {v : ℕ} (hv : v ∈ verts C.2) : v ∈ x.1 :=
  List.mem_eraseDups.1 ((isCarving_clusters x hstop).subset hC hv)

/-- Every vertex of a cluster is joined to the center by a walk of length at most `r` in any graph
that has the pairs of the cluster as edges, when `r` bounds the numbers `j < n` with
`k ^ j ≤ n`. -/
theorem exists_walk_center (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k)
    (hr : ∀ j : ℕ, j < Nat.card {v // v ∈ x.1} → k ^ j ≤ Nat.card {v // v ∈ x.1} → (j : ℝ) ≤ r)
    (hC : C ∈ clusters x stop) {W : Type*} {H : SimpleGraph W} {f : W → ℕ}
    (hf : Function.Injective f) (hverts : ∀ v ∈ verts C.2, ∃ a, f a = v)
    (hadj : ∀ a b, (f a, f b) ∈ C.2 → f a ≠ f b → H.Adj a b) {a z : W} (hz : f z = C.1)
    (ha : f a ∈ verts C.2) : ∃ p : H.Walk a z, (p.length : ℝ) ≤ r := by
  have hstop := hk.self hk₁
  obtain ⟨R, hRX, hR, hc, j, hj, -, hlt⟩ := (isCarving_clusters x hstop).exists_isCluster hC
  replace hR := hR (List.nodup_eraseDups _)
  have hlen : (ball x.2 R C.1 j).length ≤ Nat.card {v // v ∈ x.1} := by
    rw [← length_eraseDups_eq_natCard]
    exact (length_ball_le hR hc).trans (hR.subperm hRX).length_le
  rw [hj] at hverts hadj ha
  obtain ⟨p, hp⟩ := exists_walk_ball hf hverts hadj hz ha
  exact ⟨p, le_trans (by exact_mod_cast hp) (hr j ((lt_length_ball hstop hlt).trans_le hlen)
    ((pow_le_length_ball hk (zero_le_one.trans hk₁) hlt).trans (by exact_mod_cast hlen)))⟩

/-- There are at most `(k - 1) n` pairs of neighboring clusters. -/
theorem length_neighborPairs_le (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k) :
    ((neighborPairs x.2 (clusters x stop)).length : ℝ) ≤
      (k - 1) * Nat.card {v // v ∈ x.1} := by
  have h := (isCarving_clusters x (hk.self hk₁)).pairCount_le hk hk₁ (List.nodup_eraseDups _)
  rw [length_eraseDups_eq_natCard] at h
  exact le_trans (by exact_mod_cast length_neighborPairs_le_pairCount _ _) h

/-! ### The partition -/

section Partition

variable {P : Finset ({v // v ∈ x.1} × Finset {v // v ∈ x.1})}

/-- **The clusters of the algorithm are an `r`-partition**, when `r` bounds the numbers `j < n` with
`k ^ j ≤ n`. The collection `P` consists of the clusters, as sets of vertices of the graph. -/
theorem isClusterPartition_clusters (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k)
    (hr : ∀ j : ℕ, j < Nat.card {v // v ∈ x.1} → k ^ j ≤ Nat.card {v // v ∈ x.1} → (j : ℝ) ≤ r)
    (hP : ∀ p, p ∈ P ↔ ∃ C ∈ clusters x stop, C.1 = p.1.val ∧
      ∀ v : {v // v ∈ x.1}, v ∈ p.2 ↔ v.val ∈ verts C.2) :
    IsClusterPartition (graph x) r P := by
  classical
  have hstop := hk.self hk₁
  have hL := isCarving_clusters x hstop
  have hcenter : ∀ p ∈ P, p.1 ∈ p.2 := fun p hp => by
    obtain ⟨C, hC, hc, hv⟩ := (hP p).1 hp
    rw [hv, ← hc]
    exact hL.center_mem hC
  -- The walks to the center in the graph induced by a cluster.
  have hwalk : ∀ p ∈ P, ∀ a z : (p.2 : Set {v // v ∈ x.1}), z.1 = p.1 →
      ∃ q : ((graph x).induce (p.2 : Set {v // v ∈ x.1})).Walk a z, (q.length : ℝ) ≤ r := by
    intro p hp a z hz
    obtain ⟨C, hC, hc, hv⟩ := (hP p).1 hp
    refine exists_walk_center hk hk₁ hr hC (f := fun a => a.1.1)
      (Subtype.val_injective.comp Subtype.val_injective) (fun v h => ?_) (fun a b h hne => ?_)
      (by rw [hz, hc]) ((hv _).1 a.2)
    · exact ⟨⟨⟨v, mem_of_mem_clusters hstop hC h⟩, (hv _).2 h⟩, rfl⟩
    · exact graph_adj_iff_adj.2 ((eq_or_adj_of_mem_clusters hstop hC h).resolve_left hne)
  refine ⟨hcenter, fun v => ?_, fun p hp q hq hpq => ?_, fun p hp => ?_, fun p hp u c hc => ?_⟩
  · obtain ⟨C, hC, hv⟩ := exists_mem_clusters x hstop v.2
    exact ⟨(⟨C.1, mem_of_mem_clusters hstop hC (hL.center_mem hC)⟩,
      Finset.univ.filter fun v => v.val ∈ verts C.2), (hP _).2 ⟨C, hC, rfl, by simp⟩, by simpa⟩
  · obtain ⟨C, hC, hc, hv⟩ := (hP p).1 hp
    obtain ⟨D, hD, hd, hw⟩ := (hP q).1 hq
    refine Finset.disjoint_left.2 fun v hvp hvq => hpq ?_
    obtain rfl := hL.eq_of_mem hC hD ((hv v).1 hvp) ((hw v).1 hvq)
    exact Prod.ext (Subtype.ext (hc.symm.trans hd))
      (Finset.ext fun v => (hv v).trans (hw v).symm)
  · exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨p.1, hcenter p hp⟩, fun a =>
      let ⟨q, _⟩ := hwalk p hp a ⟨p.1, hcenter p hp⟩ rfl
      q.reachable.symm⟩
  · obtain ⟨q, hq⟩ := hwalk p hp u c hc
    exact le_trans (by exact_mod_cast SimpleGraph.dist_le q) hq

/-- **The clusters of the algorithm have density at most `(k - 1) n`.** -/
theorem density_clusters_le (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k)
    (hP : ∀ p, p ∈ P ↔ ∃ C ∈ clusters x stop, C.1 = p.1.val ∧
      ∀ v : {v // v ∈ x.1}, v ∈ p.2 ↔ v.val ∈ verts C.2) :
    (density (graph x) P : ℝ) ≤ (k - 1) * Nat.card {v // v ∈ x.1} := by
  classical
  have hL := isCarving_clusters x (hk.self hk₁)
  refine le_trans ?_ (length_neighborPairs_le hk hk₁)
  norm_cast
  -- The pair of neighboring clusters `e` is listed as the pair `t` of clusters of the algorithm.
  let T := (neighborPairs x.2 (clusters x stop)).toFinset
  refine le_trans ?_ (List.toFinset_card_le _ : T.card ≤ _)
  let rel (p : {v // v ∈ x.1} × Finset {v // v ∈ x.1}) (C : ℕ × List (ℕ × ℕ)) : Prop :=
    C.1 = p.1.val ∧ ∀ v : {v // v ∈ x.1}, v ∈ p.2 ↔ v.val ∈ verts C.2
  have hrel : ∀ {p q C}, rel p C → rel q C → p = q := fun {p q C} hp hq =>
    Prod.ext (Subtype.ext (hp.1.symm.trans hq.1)) (Finset.ext fun v => (hp.2 v).trans (hq.2 v).symm)
  have hex : ∀ e ∈ {e : Sym2 ({v // v ∈ x.1} × Finset {v // v ∈ x.1}) | ∃ p ∈ P, ∃ q ∈ P,
      p ≠ q ∧ e = s(p, q) ∧ ∃ u ∈ p.2, ∃ w ∈ q.2, (graph x).Adj u w},
      ∃ t ∈ T, ∃ p q, e = s(p, q) ∧ rel p t.1 ∧ rel q t.2 := by
    rintro e ⟨p, hp, q, hq, hne, rfl, u, hu, w, hw, huw⟩
    obtain ⟨C, hC, hpC⟩ := (hP p).1 hp
    obtain ⟨D, hD, hqD⟩ := (hP q).1 hq
    have hCD : neighbors x.2 C D = true := neighbors_iff.2
      ⟨u, (hpC.2 u).1 hu, w, (hqD.2 w).1 hw, (graph_adj.1 huw).2⟩
    obtain h | h | h := lt_trichotomy C.1 D.1
    · exact ⟨(C, D), List.mem_toFinset.2 (mem_neighborPairs.2 ⟨hC, hD, h, hCD⟩), p, q, rfl,
        hpC, hqD⟩
    · obtain rfl := hL.eq_of_center_eq hC hD h
      exact absurd (hrel hpC hqD) hne
    · exact ⟨(D, C), List.mem_toFinset.2 (mem_neighborPairs.2
        ⟨hD, hC, h, neighbors_comm x.2 C D ▸ hCD⟩), q, p, Sym2.eq_swap, hqD, hpC⟩
  choose! t ht p q he hp hq using hex
  rw [density, ← Set.ncard_coe_finset T]
  refine Set.ncard_le_ncard_of_injOn t (fun e h => ht e h) (fun e h e' h' htt => ?_)
    (Finset.finite_toSet _)
  rw [he e h, he e' h', hrel (hp e h) (htt ▸ hp e' h'), hrel (hq e h) (htt ▸ hq e' h')]

end Partition

/-! ### The spanner -/

/-- The edges of the spanner are the pairs of the clusters and the edges chosen for the pairs of
neighboring clusters. -/
theorem mem_spannerEdges {e : ℕ × ℕ} : e ∈ spannerEdges x stop ↔
    (∃ C ∈ clusters x stop, e ∈ C.2) ∨ ∃ p ∈ neighborPairs x.2 (clusters x stop),
      (x.2.find? (joins p.1.2 p.2.2)).getD (0, 0) = e := by
  simp [spannerEdges, treesAndJoiningEdges, joiningEdges]

/-- The edge chosen for a pair of neighboring clusters is an edge of the graph that joins them. -/
theorem find_spec {L : List (ℕ × List (ℕ × ℕ))} {E : List (ℕ × ℕ)}
    {p : (ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))} (hp : p ∈ neighborPairs E L) :
    (E.find? (joins p.1.2 p.2.2)).getD (0, 0) ∈ E ∧
      joins p.1.2 p.2.2 ((E.find? (joins p.1.2 p.2.2)).getD (0, 0)) = true := by
  have h : (E.find? (joins p.1.2 p.2.2)).isSome := by
    have := (mem_neighborPairs.1 hp).2.2.2
    rwa [List.find?_isSome, ← List.any_eq_true]
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  rw [he, Option.getD_some]
  exact ⟨List.mem_of_find?_eq_some he, List.find?_some he⟩

/-- The spanner is a subgraph of the graph. -/
theorem graph_spannerEdges_le (hstop : ∀ m, stop m m = true) :
    graph (x.1, spannerEdges x stop) ≤ graph x := by
  have key : ∀ u v : ℕ, u ≠ v → (u, v) ∈ spannerEdges x stop → adj x.2 u v = true := by
    intro u v huv h
    obtain ⟨C, hC, h⟩ | ⟨p, hp, h⟩ := mem_spannerEdges.1 h
    · exact (eq_or_adj_of_mem_clusters hstop hC h).resolve_left huv
    · exact adj_iff.2 ⟨huv, Or.inl (h ▸ (find_spec hp).1)⟩
  intro u v huv
  rw [graph_adj] at huv
  rw [graph_adj_iff_adj]
  obtain ⟨hne, h | h⟩ := huv
  · exact key _ _ hne h
  · rw [adj_comm]
    exact key _ _ hne.symm h

/-- A graph has at most as many edges as its list has pairs. -/
theorem ncard_edgeSet_graph_le (y : GraphData) : (graph y).edgeSet.ncard ≤ y.2.length := by
  classical
  let T : Finset (Sym2 ℕ) := (y.2.map fun e => s(e.1, e.2)).toFinset
  have hT : T.card ≤ y.2.length := (List.toFinset_card_le _).trans (by rw [List.length_map])
  refine le_trans ?_ hT
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
    (Sym2.map.injective Subtype.val_injective).injOn (Finset.finite_toSet _)
  rintro ⟨u, v⟩ he
  have := (graph_adj.1 ((SimpleGraph.mem_edgeSet _).1 he)).2
  simp only [T, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_map, Sym2.map_mk]
  obtain h | h := this
  · exact ⟨_, h, rfl⟩
  · exact ⟨_, h, Sym2.eq_swap⟩

/-- **The spanner of the algorithm has at most `k n` edges.** -/
theorem ncard_spannerEdges_le (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k) :
    ((graph (x.1, spannerEdges x stop)).edgeSet.ncard : ℝ) ≤ k * Nat.card {v // v ∈ x.1} := by
  have h₁ := ncard_edgeSet_graph_le (x.1, spannerEdges x stop)
  have h₂ : (spannerEdges x stop).length = ((clusters x stop).map fun C => C.2.length).sum +
      (neighborPairs x.2 (clusters x stop)).length := by
    simp [spannerEdges, treesAndJoiningEdges, joiningEdges, List.length_flatMap]
  have h₃ := (isCarving_clusters x (hk.self hk₁)).sum_length_le (List.nodup_eraseDups _)
  rw [length_eraseDups_eq_natCard] at h₃
  have h₄ := length_neighborPairs_le (x := x) hk hk₁
  have h₅ : ((graph (x.1, spannerEdges x stop)).edgeSet.ncard : ℝ) ≤
      Nat.card {v // v ∈ x.1} + (neighborPairs x.2 (clusters x stop)).length := by
    exact_mod_cast h₁.trans (h₂.trans_le (Nat.add_le_add_right h₃ _))
  linarith

/-- **The spanner of the algorithm has the stretch factor `4 r + 1`**, when `r` bounds the numbers
`j < n` with `k ^ j ≤ n`. An edge inside a cluster is replaced by the path through the center, of
length at most `2 r`. An edge between two clusters is replaced by the path through the center of
the first cluster, the chosen edge between the clusters, and the center of the second, of length at
most `r + (r + 1 + r) + r`. -/
theorem isSpanner_spannerEdges (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k)
    (hr : ∀ j : ℕ, j < Nat.card {v // v ∈ x.1} → k ^ j ≤ Nat.card {v // v ∈ x.1} →
      (j : ℝ) ≤ r) :
    IsSpanner (graph x) (graph (x.1, spannerEdges x stop)) (4 * r + 1) := by
  have hstop := hk.self hk₁
  have hL := isCarving_clusters x hstop
  rw [isSpanner_iff_walk (graph_spannerEdges_le hstop)]
  set H := graph (x.1, spannerEdges x stop)
  have hH' : ∀ {a b : {v // v ∈ x.1}}, H.Adj a b ↔ a.val ≠ b.val ∧
      ((a.val, b.val) ∈ spannerEdges x stop ∨ (b.val, a.val) ∈ spannerEdges x stop) :=
    graph_adj (x := (x.1, spannerEdges x stop))
  -- The walks to the center of a cluster, along its tree.
  have hwalk : ∀ C ∈ clusters x stop, ∀ a z : {v // v ∈ x.1}, z.val = C.1 → a.val ∈ verts C.2 →
      ∃ p : H.Walk a z, (p.length : ℝ) ≤ r := fun C hC a z hz ha =>
    exists_walk_center hk hk₁ hr hC (f := Subtype.val) Subtype.val_injective
      (fun v hv => ⟨⟨v, mem_of_mem_clusters hstop hC hv⟩, rfl⟩)
      (fun a b h hne => hH'.2 ⟨hne, Or.inl (mem_spannerEdges.2 (Or.inl ⟨C, hC, h⟩))⟩) hz ha
  -- The walks between two vertices of a cluster, through its center.
  have hin : ∀ C ∈ clusters x stop, ∀ a b : {v // v ∈ x.1}, a.val ∈ verts C.2 →
      b.val ∈ verts C.2 → ∃ p : H.Walk a b, (p.length : ℝ) ≤ 2 * r := fun C hC a b ha hb => by
    let z : {v // v ∈ x.1} := ⟨C.1, mem_of_mem_clusters hstop hC (hL.center_mem hC)⟩
    obtain ⟨p, hp⟩ := hwalk C hC a z rfl ha
    obtain ⟨q, hq⟩ := hwalk C hC b z rfl hb
    refine ⟨p.append q.reverse, ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    push_cast
    linarith
  -- The walks between two clusters, through the chosen edge.
  have hbetween : ∀ C ∈ clusters x stop, ∀ D ∈ clusters x stop, C.1 < D.1 →
      neighbors x.2 C D = true → ∀ u w : {v // v ∈ x.1}, u.val ∈ verts C.2 → w.val ∈ verts D.2 →
      ∃ p : H.Walk u w, (p.length : ℝ) ≤ 4 * r + 1 := fun C hC D hD hCD h u w hu hw => by
    have hp : (C, D) ∈ neighborPairs x.2 (clusters x stop) := mem_neighborPairs.2 ⟨hC, hD, hCD, h⟩
    obtain ⟨-, he⟩ := find_spec hp
    have hmem := mem_spannerEdges.2 (Or.inr ⟨_, hp, rfl⟩)
    generalize (x.2.find? (joins C.2 D.2)).getD (0, 0) = e at he hmem
    have hne : ∀ a b, a ∈ verts C.2 → b ∈ verts D.2 → a ≠ b := by
      rintro a _ ha hb rfl
      exact hCD.ne (congrArg Prod.fst (hL.eq_of_mem hC hD ha hb))
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : {v // v ∈ x.1}, a.val ∈ verts C.2 ∧ b.val ∈ verts D.2 ∧
        H.Adj a b := by
      simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ := he
      · exact ⟨⟨e.1, mem_of_mem_clusters hstop hC h₁⟩, ⟨e.2, mem_of_mem_clusters hstop hD h₂⟩,
          h₁, h₂, hH'.2 ⟨hne _ _ h₁ h₂, Or.inl hmem⟩⟩
      · exact ⟨⟨e.2, mem_of_mem_clusters hstop hC h₁⟩, ⟨e.1, mem_of_mem_clusters hstop hD h₂⟩,
          h₁, h₂, hH'.2 ⟨hne _ _ h₁ h₂, Or.inr hmem⟩⟩
    obtain ⟨p, hp⟩ := hin C hC u a hu ha
    obtain ⟨q, hq⟩ := hin D hD b w hb hw
    refine ⟨p.append (.cons hab q), ?_⟩
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
    push_cast
    linarith
  intro u w huw
  obtain ⟨C, hC, hu⟩ := exists_mem_clusters x hstop u.2
  obtain ⟨D, hD, hw⟩ := exists_mem_clusters x hstop w.2
  have hCD : neighbors x.2 C D = true := neighbors_iff.2 ⟨u, hu, w, hw, (graph_adj.1 huw).2⟩
  obtain h | h | h := lt_trichotomy C.1 D.1
  · exact hbetween C hC D hD h hCD u w hu hw
  · obtain rfl := hL.eq_of_center_eq hC hD h
    obtain ⟨p, hp⟩ := hin C hC u w hu hw
    have : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
    exact ⟨p, by linarith⟩
  · obtain ⟨p, hp⟩ := hbetween D hD C hC h (neighbors_comm x.2 C D ▸ hCD) w u hw hu
    exact ⟨p.reverse, by rwa [SimpleGraph.Walk.length_reverse]⟩

end Peleg1989.BallGrowing
