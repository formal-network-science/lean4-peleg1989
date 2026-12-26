module

public import Peleg1989.Section3.Algorithm.TreeOfList
public import Peleg1989.Section3.FiveSpanner

/-! # Section 3: the algorithm computes the leaders, the suppliers and the 5-spanner

For a connected graph with a clique tree given by a list `L`, the functions `pathLengths`, `leader`,
`supplier` and `shallowest` return the lengths `p(K)`, the leaders `v_K`, the suppliers `s(K)` and
the maximal cliques `C(w)` of the rooted clique tree of `L`, and the edges `treeEdges L W` are those
of `E_3 ∪ E_4`. -/

@[expose] public section

namespace Peleg1989.ListConstruction

/-! ### Searches in lists -/

/-- `leastOf` returns the least element of a list that is not empty. -/
theorem leastOf_spec {l : List ℕ} (hl : l ≠ []) : leastOf l ∈ l ∧ ∀ u ∈ l, leastOf l ≤ u := by
  rw [leastOf]
  cases h : l.find? fun v => l.all fun u => decide (v ≤ u) with
  | none =>
    obtain ⟨m, hm, hmin⟩ := l.toFinset.exists_min_image id
      (by obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl; exact ⟨a, List.mem_toFinset.2 ha⟩)
    refine absurd ?_ (List.find?_eq_none.1 h m (List.mem_toFinset.1 hm))
    simpa using fun u hu => hmin u (List.mem_toFinset.2 hu)
  | some v =>
    refine ⟨List.mem_of_find?_eq_some h, ?_⟩
    simpa using List.find?_some h

/-- The first element of a sorted list with the property `p` is the least one. -/
theorem find?_of_pairwise {r : ℕ → ℕ → Prop} {p : ℕ → Bool} {b : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise r → l.find? p = some b → ∀ c ∈ l, p c = true → c = b ∨ r b c := by
  intro l hl hb c hc hpc
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.find?_cons] at hb
    by_cases hpa : p a = true
    · obtain rfl : a = b := by simpa [hpa] using hb
      exact (List.mem_cons.1 hc).imp_right (hl.1 c)
    · simp only [hpa] at hb
      exact ih hl.2 hb ((List.mem_cons.1 hc).resolve_left fun h => hpa (h ▸ hpc))

/-- A search succeeds if the list has an element with the property. -/
theorem exists_find?_eq_some {l : List ℕ} {p : ℕ → Bool} (h : ∃ a ∈ l, p a = true) :
    ∃ b, l.find? p = some b := by
  cases h' : l.find? p with
  | none =>
    obtain ⟨a, ha, hpa⟩ := h
    exact absurd hpa (List.find?_eq_none.1 h' a ha)
  | some b => exact ⟨b, rfl⟩

variable {W : List ℕ} {E : List (ℕ × ℕ)} {L : List Node}
  (h : IsCliqueTreeList E W L) (hW : W ≠ [])

/-! ### The lengths of the shortest paths -/

/-- The entry `i` of the list of the lengths. -/
abbrev lengthAt (L : List Node) (i : ℕ) : ℕ := (pathLengths L).getD i 0

/-- Each length is computed from the lengths of the nodes before it. -/
theorem lengthAt_eq {i : ℕ} (hi : i < L.length) :
    lengthAt L i = pathLengthStep L (List.courseOfValues (pathLengthStep L) i) := by
  rw [lengthAt, pathLengths, List.getD_courseOfValues _ _ hi, List.courseOfValuesVal]

include h in
/-- The length `p(R)` of the root is 0. -/
theorem lengthAt_zero : lengthAt L 0 = 0 := by
  by_cases hL : 0 < L.length
  · rw [lengthAt_eq hL, pathLengthStep]
    simp [h.path_zero]
  · rw [lengthAt, List.getD_eq_default]
    simpa [pathLengths] using hL

/-- The test `meetsB` decides whether two nodes have a vertex in common. -/
theorem inter_nonempty_iff {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    ((nodeClique h hW j).1 ∩ (nodeClique h hW i).1).Nonempty ↔
      meetsB (clique L j) (clique L i) = true := by
  rw [meetsB_iff]
  constructor
  · rintro ⟨v, hv, hv'⟩
    exact ⟨v.1, (mem_nodeClique h hW hj).1 hv, (mem_nodeClique h hW hi).1 hv'⟩
  · rintro ⟨u, hu, hu'⟩
    exact ⟨⟨u, h.subset j u hu⟩, (mem_nodeClique h hW hj).2 hu, (mem_nodeClique h hW hi).2 hu'⟩

/-- The recursion of the lengths `p(K)`. In a connected graph every node other than the root has a
vertex in common with its parent, by Lemma 3.9. -/
theorem lengthAt_spec (hc : (graph (W, E)).Connected) {i : ℕ} (hi : i < L.length) (h0 : 0 < i) :
    (∃ j ∈ path L i, ((nodeClique h hW j).1 ∩ (nodeClique h hW i).1).Nonempty ∧
      lengthAt L i = lengthAt L j + 1) ∧
    ∀ j ∈ path L i, ((nodeClique h hW j).1 ∩ (nodeClique h hW i).1).Nonempty →
      lengthAt L i ≤ lengthAt L j + 1 := by
  have hnum := isNumbered_rootedTree h hW
  obtain ⟨k, hk, hpath, hadj⟩ := hnum.parent i hi h0
  have hki := (inter_nonempty_iff h hW hi (hk.trans hi)).1
    (lemma3_9 hc (rootedTree h hW).isCliqueTree hadj)
  have hne : path L i ≠ [] := by simp [hpath]
  have htable {j : ℕ} (hj : j ∈ path L i) :
      (List.courseOfValues (pathLengthStep L) i).getD j 0 = lengthAt L j := by
    have hji := (hnum.lt_of_mem_path i hi j hj).1
    rw [List.getD_courseOfValues _ _ hji, lengthAt, pathLengths,
      List.getD_courseOfValues _ _ (hji.trans hi)]
  set l := ((path L i).filter fun j => meetsB (clique L j) (clique L i)).map fun j =>
    (List.courseOfValues (pathLengthStep L) i).getD j 0 with hl
  have hlen : lengthAt L i = leastOf l + 1 := by
    rw [lengthAt_eq hi, pathLengthStep]
    simp only [List.length_courseOfValues, hne, ↓reduceIte, hl]
  have hmem {a : ℕ} : a ∈ l ↔ ∃ j ∈ path L i, meetsB (clique L j) (clique L i) = true ∧
      lengthAt L j = a := by
    rw [hl, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj, hm⟩ := List.mem_filter.1 hj
      exact ⟨j, hj, hm, (htable hj).symm⟩
    · rintro ⟨j, hj, hm, rfl⟩
      exact ⟨j, List.mem_filter.2 ⟨hj, hm⟩, htable hj⟩
  have hlne : l ≠ [] := List.ne_nil_of_mem (hmem.2 ⟨k, by simp [hpath], hki, rfl⟩)
  obtain ⟨hleast, hle⟩ := leastOf_spec hlne
  have hlt {j : ℕ} (hj : j ∈ path L i) : j < L.length :=
    (hnum.lt_of_mem_path i hi j hj).1.trans hi
  constructor
  · obtain ⟨j, hj, hm, hPj⟩ := hmem.1 hleast
    exact ⟨j, hj, (inter_nonempty_iff h hW hi (hlt hj)).2 hm, by rw [hlen, hPj]⟩
  · intro j hj hm
    rw [hlen]
    exact Nat.add_le_add_right
      (hle _ (hmem.2 ⟨j, hj, (inter_nonempty_iff h hW hi (hlt hj)).1 hm, rfl⟩)) 1

/-- The list `pathLengths L` holds the lengths `p(K)`. -/
theorem pathLength_nodeClique (hc : (graph (W, E)).Connected) {i : ℕ} (hi : i < L.length) :
    (rootedTree h hW).pathLength (nodeClique h hW i) = lengthAt L i :=
  (isNumbered_rootedTree h hW).pathLength_eq (lengthAt_zero h)
    (fun _ hi h0 => lengthAt_spec h hW hc hi h0) hi

/-! ### Leaders, suppliers and shallowest cliques -/

/-- `leader` returns the leader of each node. -/
theorem isLeader_leader (hc : (graph (W, E)).Connected) {i : ℕ} (hi : i < L.length) :
    ∃ hv : leader L (pathLengths L) i ∈ W,
      (rootedTree h hW).IsLeader (nodeClique h hW i) ⟨leader L (pathLengths L) i, hv⟩ := by
  have hnum := isNumbered_rootedTree h hW
  have hWne := List.exists_mem_of_ne_nil W hW
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have hlead : leader L (pathLengths L) 0 = leastOf (clique L 0) := by
      simp [leader, h.path_zero]
    obtain ⟨hmem, hle⟩ := leastOf_spec (h.clique_ne_nil hWne hi)
    rw [← hlead] at hmem hle
    exact ⟨h.subset 0 _ hmem, hnum.isLeader_root ⟨(mem_nodeClique h hW hi).2 hmem,
      fun v hv => hle v.1 ((mem_nodeClique h hW hi).1 hv)⟩⟩
  · have hlt {j : ℕ} (hj : j ∈ path L i) : j < L.length :=
      (hnum.lt_of_mem_path i hi j hj).1.trans hi
    have hne : path L i ≠ [] := by
      obtain ⟨j, -, hpath, -⟩ := h.parent i hi h0
      simp [hpath]
    obtain ⟨j, hj, hmeet, hPj⟩ := (lengthAt_spec h hW hc hi h0).1
    obtain ⟨t, ht⟩ := exists_find?_eq_some (l := path L i) (p := fun j =>
      meetsB (clique L j) (clique L i) &&
        decide ((pathLengths L).getD j 0 + 1 = (pathLengths L).getD i 0))
      ⟨j, hj, Bool.and_eq_true_iff.2 ⟨(inter_nonempty_iff h hW hi (hlt hj)).1 hmeet,
        decide_eq_true hPj.symm⟩⟩
    have htail : tail L (pathLengths L) i = t := by rw [tail, ht, Option.getD_some]
    have htpath := List.mem_of_find?_eq_some ht
    have htp := List.find?_some ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htp
    have hfirst := find?_of_pairwise (hnum.pairwise_path i hi) ht
    have hlead : leader L (pathLengths L) i =
        leastOf ((clique L i).filter fun v => decide (v ∈ clique L t)) := by
      simp [leader, hne, htail]
    obtain ⟨u, hu, hu'⟩ := meetsB_iff.1 htp.1
    obtain ⟨hmem, hle⟩ := leastOf_spec
      (List.ne_nil_of_mem (List.mem_filter (p := fun v => decide (v ∈ clique L t)).2
        ⟨hu', decide_eq_true hu⟩))
    rw [← hlead] at hmem hle
    obtain ⟨hmem, hmem'⟩ := List.mem_filter.1 hmem
    refine ⟨h.subset i _ hmem, hnum.isLeader_of_isLeast hc
      (fun i hi => pathLength_nodeClique h hW hc hi) hi h0 htpath htp.2 (fun j hj hm hPj => ?_)
      ⟨⟨(mem_nodeClique h hW (hlt htpath)).2 (of_decide_eq_true hmem'),
        (mem_nodeClique h hW hi).2 hmem⟩, fun v hv => ?_⟩⟩
    · exact hfirst j hj (Bool.and_eq_true_iff.2
        ⟨(inter_nonempty_iff h hW hi (hlt hj)).1 hm, decide_eq_true hPj⟩)
    · exact hle v.1 (List.mem_filter.2 ⟨(mem_nodeClique h hW hi).1 hv.2,
        decide_eq_true ((mem_nodeClique h hW (hlt htpath)).1 hv.1)⟩)

/-- The root is an ancestor of every other node. -/
theorem IsListTree.zero_mem_path {R : ℕ → ℕ → Prop} {S : Set ℕ} (h : IsListTree R S L) :
    ∀ i < L.length, 0 < i → 0 ∈ path L i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi h0
    obtain ⟨j, hj, hpath, -⟩ := h.parent i hi h0
    rw [hpath]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · exact List.mem_append_left _ (ih j hj (hj.trans hi) hj0)

/-- `supplier` returns the supplier of each node. -/
theorem isSupplier_supplier (hc : (graph (W, E)).Connected) {i : ℕ} (hi : i < L.length) :
    supplier L (pathLengths L) i < L.length ∧
      (rootedTree h hW).IsSupplier (nodeClique h hW i)
        (nodeClique h hW (supplier L (pathLengths L) i)) := by
  have hnum := isNumbered_rootedTree h hW
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · have hsupp : supplier L (pathLengths L) 0 = 0 := by simp [supplier, h.path_zero]
    rw [hsupp]
    exact ⟨hi, fun _ => rfl, fun hne => absurd rfl hne⟩
  · obtain ⟨j, -, -, hPj⟩ := (lengthAt_spec h hW hc hi h0).1
    obtain ⟨s, hs⟩ := exists_find?_eq_some (l := (path L i).reverse) (p := fun j =>
      decide ((pathLengths L).getD j 0 < (pathLengths L).getD i 0))
      ⟨0, List.mem_reverse.2 (h.zero_mem_path i hi h0),
        decide_eq_true (by
          change lengthAt L 0 < lengthAt L i
          rw [lengthAt_zero h, hPj]
          exact Nat.succ_pos _)⟩
    have hsupp : supplier L (pathLengths L) i = s := by rw [supplier, hs, Option.getD_some]
    have hspath := List.mem_reverse.1 (List.mem_of_find?_eq_some hs)
    have hlast := find?_of_pairwise (List.pairwise_reverse.2 (hnum.pairwise_path i hi)) hs
    rw [hsupp]
    refine ⟨(hnum.lt_of_mem_path i hi s hspath).1.trans hi, hnum.isSupplier_of_deepest
      (fun i hi => pathLength_nodeClique h hW hc hi) hi h0 hspath
      (by simpa using List.find?_some hs) fun j hj hPj => ?_⟩
    exact hlast j (List.mem_reverse.2 hj) (by simpa using hPj)

/-- `shallowest` returns the shallowest maximal clique that contains a vertex. -/
theorem isShallowest_shallowest (w : {v // v ∈ W}) :
    shallowest L w.1 < L.length ∧
      (rootedTree h hW).IsShallowest w (nodeClique h hW (shallowest L w.1)) := by
  obtain ⟨k, hk, hwk⟩ := h.exists_mem w.2
  obtain ⟨i, hi⟩ := exists_find?_eq_some (l := List.range L.length)
    (p := fun i => decide (w.1 ∈ clique L i)) ⟨k, List.mem_range.2 hk, decide_eq_true hwk⟩
  have hshallow : shallowest L w.1 = i := by rw [shallowest, hi, Option.getD_some]
  have hiL := List.mem_range.1 (List.mem_of_find?_eq_some hi)
  have hwi : w.1 ∈ clique L i := by simpa using List.find?_some hi
  have hfirst := find?_of_pairwise List.pairwise_lt_range hi
  rw [hshallow]
  refine ⟨hiL, (isNumbered_rootedTree h hW).isShallowest_of_first ?_ hiL
    ((mem_nodeClique h hW hiL).2 hwi) fun k hk hwk => ?_⟩
  · intro i hi k hk v hv hv'
    obtain ⟨j, hj, hpath, hcommon⟩ := h.parent i hi (by omega)
    exact ⟨j, by simp [hpath], (mem_nodeClique h hW (hj.trans hi)).2 (hcommon k hk v.1
      ((mem_nodeClique h hW hi).1 hv) ((mem_nodeClique h hW (hk.trans hi)).1 hv'))⟩
  · have hkL := hk.trans hiL
    have := hfirst k (List.mem_range.2 hkL)
      (decide_eq_true ((mem_nodeClique h hW hkL).1 hwk))
    omega

/-! ### The edges -/

/-- The leader of the node `i` is the vertex that `leader` returns. -/
theorem isLeader_iff (hc : (graph (W, E)).Connected) {i : ℕ} (hi : i < L.length)
    {v : {v // v ∈ W}} : (rootedTree h hW).IsLeader (nodeClique h hW i) v ↔
      v.1 = leader L (pathLengths L) i := by
  obtain ⟨hv, hlead⟩ := isLeader_leader h hW hc hi
  constructor
  · intro hv'
    exact congrArg Subtype.val
      (((rootedTree h hW).existsUnique_isLeader hc (nodeClique h hW i)).unique hv' hlead)
  · intro hv'
    rwa [show v = ⟨_, hv⟩ from Subtype.ext hv']

/-- The pairs of `edges₃` are the edges `(w, v_{C(w)})` with `w ≠ v_R`. -/
theorem mem_edges₃_iff (hc : (graph (W, E)).Connected) {a b : {v // v ∈ W}} :
    (a.1, b.1) ∈ edges₃ L (pathLengths L) W ↔ ∃ A, ¬ (rootedTree h hW).IsLeader
      (rootedTree h hW).root a ∧ (rootedTree h hW).IsShallowest a A ∧
        (rootedTree h hW).IsLeader A b := by
  obtain ⟨hlt, hshallow⟩ := isShallowest_shallowest h hW a
  have h0 := h.length_pos (List.exists_mem_of_ne_nil W hW)
  have hroot : (rootedTree h hW).IsLeader (rootedTree h hW).root a ↔ _ :=
    isLeader_iff h hW hc h0
  rw [edges₃, List.mem_map, hroot]
  constructor
  · rintro ⟨w, hw, he⟩
    obtain ⟨-, hw⟩ := List.mem_filter.1 hw
    obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 he
    exact ⟨_, of_decide_eq_true hw, hshallow, (isLeader_iff h hW hc hlt).2 hb.symm⟩
  · rintro ⟨A, ha, hA, hb⟩
    obtain rfl := ((rootedTree h hW).existsUnique_isShallowest a).unique hA hshallow
    exact ⟨a.1, List.mem_filter.2 ⟨a.2, decide_eq_true ha⟩,
      Prod.ext rfl ((isLeader_iff h hW hc hlt).1 hb).symm⟩

/-- The pairs of `edges₄` are the edges `(v_{s(K)}, v_K)` with `v_K ≠ v_R`. -/
theorem mem_edges₄_iff (hc : (graph (W, E)).Connected) {a b : {v // v ∈ W}} :
    (a.1, b.1) ∈ edges₄ L (pathLengths L) ↔ ∃ A S, (rootedTree h hW).IsLeader A b ∧
      ¬ (rootedTree h hW).IsLeader (rootedTree h hW).root b ∧
        (rootedTree h hW).IsSupplier A S ∧ (rootedTree h hW).IsLeader S a := by
  have h0 := h.length_pos (List.exists_mem_of_ne_nil W hW)
  have hroot : (rootedTree h hW).IsLeader (rootedTree h hW).root b ↔ _ :=
    isLeader_iff h hW hc h0
  rw [edges₄, List.mem_map, hroot]
  constructor
  · rintro ⟨i, hi, he⟩
    obtain ⟨hi, hne⟩ := List.mem_filter.1 hi
    have hi := List.mem_range.1 hi
    obtain ⟨ha, hb⟩ := Prod.ext_iff.1 he
    obtain ⟨hlt, hsupp⟩ := isSupplier_supplier h hW hc hi
    refine ⟨_, _, (isLeader_iff h hW hc hi).2 hb.symm, ?_, hsupp,
      (isLeader_iff h hW hc hlt).2 ha.symm⟩
    exact fun hb' => of_decide_eq_true hne (hb.trans hb')
  · rintro ⟨A, S, hb, hne, hS, ha⟩
    obtain ⟨i, hi, rfl⟩ := nodeClique_surjective h hW A
    obtain ⟨hlt, hsupp⟩ := isSupplier_supplier h hW hc hi
    obtain rfl := ((rootedTree h hW).existsUnique_isSupplier hc _).unique hS hsupp
    have hb := (isLeader_iff h hW hc hi).1 hb
    exact ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, decide_eq_true (hb ▸ hne)⟩,
      Prod.ext ((isLeader_iff h hW hc hlt).1 ha).symm hb.symm⟩

/-- The graph of `treeEdges L W` is the spanner `G' = (V, E_3 ∪ E_4)` of the rooted clique tree. -/
theorem graph_treeEdges (hc : (graph (W, E)).Connected) :
    graph (W, treeEdges L W) = (rootedTree h hW).fiveSpanner := by
  have hpair (a b : {v // v ∈ W}) : (a.1, b.1) ∈ treeEdges L W →
      s(a, b) ∈ (rootedTree h hW).edges₃ ∪ (rootedTree h hW).edges₄ := by
    intro hab
    rcases List.mem_append.1 hab with hab | hab
    · obtain ⟨A, h₁, h₂, h₃⟩ := (mem_edges₃_iff h hW hc).1 hab
      exact .inl ⟨a, A, b, h₁, h₂, h₃, rfl⟩
    · obtain ⟨A, S, h₁, h₂, h₃, h₄⟩ := (mem_edges₄_iff h hW hc).1 hab
      exact .inr ⟨A, S, a, b, h₁, h₂, h₃, h₄, rfl⟩
  ext u v
  rw [graph_adj, RootedCliqueTree.fiveSpanner, SimpleGraph.fromEdgeSet_adj, and_comm, Ne, Ne,
    Subtype.ext_iff]
  refine and_congr_left fun _ => ⟨fun huv => ?_, fun huv => ?_⟩
  · rcases huv with huv | huv
    · exact hpair u v huv
    · exact Sym2.eq_swap ▸ hpair v u huv
  · rcases huv with ⟨a, A, b, h₁, h₂, h₃, he⟩ | ⟨A, S, a, b, h₁, h₂, h₃, h₄, he⟩
    · have hab := List.mem_append_left (edges₄ L (pathLengths L))
        ((mem_edges₃_iff h hW hc).2 ⟨A, h₁, h₂, h₃⟩)
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl hab, .inr hab]
    · have hab := List.mem_append_right (edges₃ L (pathLengths L) W)
        ((mem_edges₄_iff h hW hc).2 ⟨A, S, h₁, h₂, h₃, h₄⟩)
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl hab, .inr hab]

include h hW in
/-- The computed edges join vertices of the graph. -/
theorem mem_of_mem_treeEdges (hc : (graph (W, E)).Connected) {e : ℕ × ℕ}
    (he : e ∈ treeEdges L W) : e.1 ∈ W ∧ e.2 ∈ W := by
  rcases List.mem_append.1 he with he | he
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    have hw := (List.mem_filter.1 hw).1
    exact ⟨hw, (isLeader_leader h hW hc (isShallowest_shallowest h hW ⟨w, hw⟩).1).1⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi := List.mem_range.1 (List.mem_filter.1 hi).1
    exact ⟨(isLeader_leader h hW hc (isSupplier_supplier h hW hc hi).1).1,
      (isLeader_leader h hW hc hi).1⟩

/-- **Theorem 3.18** for a connected chordal graph: the computed edges form a 5-spanner with at most
`2n - 2` edges, by Lemmas 3.16 and 3.17. -/
theorem isSpanner_treeEdges {W : List ℕ} {E : List (ℕ × ℕ)} (hW : W ≠ [])
    (hG : IsChordal (graph (W, E))) (hc : (graph (W, E)).Connected) :
    IsSpanner (graph (W, E)) (graph (W, treeEdges (cliqueTree E W) W)) 5 ∧
      (graph (W, treeEdges (cliqueTree E W) W)).edgeSet.ncard ≤ 2 * Nat.card {v // v ∈ W} - 2 := by
  have h := isListTree_cliqueTree hG
  rw [graph_treeEdges h hW hc]
  exact ⟨(rootedTree h hW).lemma3_17 hc, ((rootedTree h hW).lemma3_16 hc).2.2.2⟩

end Peleg1989.ListConstruction
