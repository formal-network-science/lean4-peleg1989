module

public import Peleg1989.Section3.FiveSpanner

/-! # Section 3: the Example, Figures 6, 7 and 8

The vertices and the maximal cliques are numbered from 0: the vertex `i` is the vertex `i + 1` of
the paper, and `figure6Clique i` is its maximal clique `K_{i+1}`. -/

@[expose] public section

namespace Peleg1989

/-- The graph of Figure 6. -/
def figure6 : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(1, 4), s(3, 4), s(0, 5),
    s(5, 6), s(5, 7), s(6, 7)}

/-- The maximal cliques of the Example: `K_1 = {1, 2, 3}`, `K_2 = {2, 3, 4}`, `K_3 = {2, 4, 5}`,
`K_4 = {1, 6}` and `K_5 = {6, 7, 8}`. -/
def figure6Clique : Fin 5 → Set (Fin 8) :=
  ![{0, 1, 2}, {1, 2, 3}, {1, 3, 4}, {0, 5}, {5, 6, 7}]

/-- The arcs of the tree of Figure 7, oriented away from the root `K_1`. -/
def figure7Arcs : Set (Fin 5 × Fin 5) := {(0, 1), (1, 2), (0, 3), (3, 4)}

/-- The labeled arcs of the multigraph `H` of Figure 8: the triples of the tail, the head and the
label. -/
def figure8Arcs : Set (Fin 5 × Fin 5 × Fin 8) :=
  {(0, 1, 1), (0, 1, 2), (0, 2, 1), (1, 2, 1), (1, 2, 3), (0, 3, 0), (3, 4, 5)}

/-! ### The graph of Figure 6 and its maximal cliques -/

/-- The edges of the graph of Figure 6, as a finite set. -/
private def edgeFinset6 : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(1, 3), s(2, 3), s(1, 4), s(3, 4), s(0, 5), s(5, 6), s(5, 7),
    s(6, 7)}

private theorem figure6_adj {u v : Fin 8} : figure6.Adj u v ↔ s(u, v) ∈ edgeFinset6 ∧ u ≠ v := by
  simp only [figure6, SimpleGraph.fromEdgeSet_adj, edgeFinset6, Finset.mem_insert,
    Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]

private instance : DecidableRel figure6.Adj := fun _ _ => decidable_of_iff' _ figure6_adj

/-- The maximal cliques of the Example, as finite sets. -/
private def cliqueFinset6 : Fin 5 → Finset (Fin 8) :=
  ![{0, 1, 2}, {1, 2, 3}, {1, 3, 4}, {0, 5}, {5, 6, 7}]

private theorem mem_figure6Clique {i : Fin 5} {v : Fin 8} :
    v ∈ figure6Clique i ↔ v ∈ cliqueFinset6 i := by
  fin_cases i <;> simp [figure6Clique, cliqueFinset6]

private instance (i : Fin 5) (v : Fin 8) : Decidable (v ∈ figure6Clique i) :=
  decidable_of_iff' _ mem_figure6Clique

private theorem isClique_figure6Clique (i : Fin 5) : figure6.IsClique (figure6Clique i) := by
  have h : ∀ i, ∀ u ∈ cliqueFinset6 i, ∀ v ∈ cliqueFinset6 i, u ≠ v → figure6.Adj u v := by
    decide
  exact fun u hu v hv => h i u (mem_figure6Clique.1 hu) v (mem_figure6Clique.1 hv)

private theorem eq_of_figure6Clique_subset {i j : Fin 5} (h : figure6Clique i ⊆ figure6Clique j) :
    i = j := by
  have h' : ∀ i j, cliqueFinset6 i ⊆ cliqueFinset6 j → i = j := by decide
  exact h' i j fun v hv => mem_figure6Clique.1 (h (mem_figure6Clique.2 hv))

/-- Every clique of the graph of Figure 6 is contained in one of `K_1, …, K_5`. The vertices are
eliminated one after the other, in the order 5, 7, 8, 6, 1 of the paper's numbering: the neighbors
of each of them among the remaining vertices are in one of these cliques. -/
private theorem exists_subset_figure6Clique {K : Set (Fin 8)} (hK : figure6.IsClique K) :
    ∃ i, K ⊆ figure6Clique i := by
  have key : ∀ v ∈ K, ∀ x ∈ K, x = v ∨ figure6.Adj v x := fun v hv x hx => by
    by_cases h : x = v
    · exact .inl h
    · exact .inr (hK hv hx (Ne.symm h))
  by_cases h₄ : 4 ∈ K
  · have h : ∀ x : Fin 8, x = 4 ∨ figure6.Adj 4 x → x ∈ figure6Clique 2 := by decide
    exact ⟨2, fun x hx => h x (key 4 h₄ x hx)⟩
  by_cases h₆ : 6 ∈ K
  · have h : ∀ x : Fin 8, x = 6 ∨ figure6.Adj 6 x → x ∈ figure6Clique 4 := by decide
    exact ⟨4, fun x hx => h x (key 6 h₆ x hx)⟩
  by_cases h₇ : 7 ∈ K
  · have h : ∀ x : Fin 8, x = 7 ∨ figure6.Adj 7 x → x ∈ figure6Clique 4 := by decide
    exact ⟨4, fun x hx => h x (key 7 h₇ x hx)⟩
  by_cases h₅ : 5 ∈ K
  · have h : ∀ x : Fin 8, x = 5 ∨ figure6.Adj 5 x → x ≠ 6 → x ≠ 7 → x ∈ figure6Clique 3 := by
      decide
    exact ⟨3, fun x hx => h x (key 5 h₅ x hx) (by rintro rfl; exact h₆ hx)
      (by rintro rfl; exact h₇ hx)⟩
  by_cases h₀ : 0 ∈ K
  · have h : ∀ x : Fin 8, x = 0 ∨ figure6.Adj 0 x → x ≠ 5 → x ∈ figure6Clique 0 := by decide
    exact ⟨0, fun x hx => h x (key 0 h₀ x hx) (by rintro rfl; exact h₅ hx)⟩
  · have h : ∀ x : Fin 8, x ≠ 4 → x ≠ 6 → x ≠ 7 → x ≠ 5 → x ≠ 0 → x ∈ figure6Clique 1 := by
      decide
    exact ⟨1, fun x hx => h x (by rintro rfl; exact h₄ hx) (by rintro rfl; exact h₆ hx)
      (by rintro rfl; exact h₇ hx) (by rintro rfl; exact h₅ hx) (by rintro rfl; exact h₀ hx)⟩

private theorem maximal_isClique_figure6_iff (K : Set (Fin 8)) :
    Maximal figure6.IsClique K ↔ ∃ i, K = figure6Clique i := by
  constructor
  · intro hK
    obtain ⟨i, hi⟩ := exists_subset_figure6Clique hK.1
    exact ⟨i, hi.antisymm (hK.2 (isClique_figure6Clique i) hi)⟩
  · rintro ⟨i, rfl⟩
    refine ⟨isClique_figure6Clique i, fun K hK hiK => ?_⟩
    obtain ⟨j, hj⟩ := exists_subset_figure6Clique hK
    obtain rfl := eq_of_figure6Clique_subset (hiK.trans hj)
    exact hj

/-- A graph is connected if every vertex other than `t` has a neighbor of lower rank. -/
private theorem connected_of_rank {α : Type*} {H : SimpleGraph α} (rank : α → ℕ) (t : α)
    (h : ∀ a, a ≠ t → ∃ b, rank b < rank a ∧ H.Adj b a) : H.Connected := by
  have key : ∀ n a, rank a = n → H.Reachable t a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rintro a rfl
      by_cases hat : a = t
      · rw [hat]
      · obtain ⟨b, hb, hba⟩ := h a hat
        exact (ih _ hb b rfl).trans hba.reachable
  exact (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨t, fun a => key _ a rfl⟩

private theorem figure6_connected : figure6.Connected := by
  have h : ∀ a : Fin 8, a ≠ 0 → ∃ b, b.val < a.val ∧ figure6.Adj b a := by decide
  exact connected_of_rank Fin.val 0 h

/-! ### The tree of Figure 7 -/

/-- The arcs of the tree of Figure 7, as a finite set. -/
private def arcFinset7 : Finset (Fin 5 × Fin 5) := {(0, 1), (1, 2), (0, 3), (3, 4)}

private theorem mem_figure7Arcs {a : Fin 5 × Fin 5} : a ∈ figure7Arcs ↔ a ∈ arcFinset7 := by
  simp [figure7Arcs, arcFinset7]

/-- The tree of Figure 7, without the orientation, on the indices of the maximal cliques. -/
private def indexTree : SimpleGraph (Fin 5) where
  Adj i j := (i, j) ∈ arcFinset7 ∨ (j, i) ∈ arcFinset7
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private instance : DecidableRel indexTree.Adj := fun i j =>
  inferInstanceAs (Decidable ((i, j) ∈ arcFinset7 ∨ (j, i) ∈ arcFinset7))

private theorem indexTree_isTree : indexTree.IsTree := by
  have h : ∀ i : Fin 5, i ≠ 0 → ∃ j, j.val < i.val ∧ indexTree.Adj j i := by decide
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨connected_of_rank Fin.val 0 h, ?_⟩
  have he : indexTree.edgeSet =
      (({s(0, 1), s(1, 2), s(0, 3), s(3, 4)} : Finset (Sym2 (Fin 5))) : Set (Sym2 (Fin 5))) := by
    have h' : ∀ i j : Fin 5, indexTree.Adj i j ↔
        s(i, j) ∈ ({s(0, 1), s(1, 2), s(0, 3), s(3, 4)} : Finset (Sym2 (Fin 5))) := by decide
    ext e
    induction e with
    | _ i j => exact h' i j
  rw [Nat.card_coe_set_eq, he, Set.ncard_coe_finset, Nat.card_fin]
  decide

/-- The numbering of the maximal cliques of the graph of Figure 6. -/
private noncomputable def cliqueEquiv : Fin 5 ≃ MaxClique figure6 :=
  Equiv.ofBijective (fun i => ⟨figure6Clique i, (maximal_isClique_figure6_iff _).2 ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => eq_of_figure6Clique_subset (congrArg Subtype.val h).subset, fun K => by
      obtain ⟨i, hi⟩ := (maximal_isClique_figure6_iff K.1).1 K.2
      exact ⟨i, Subtype.ext hi.symm⟩⟩

private theorem cliqueEquiv_val (i : Fin 5) : (cliqueEquiv i).1 = figure6Clique i := rfl

/-- The tree of Figure 7 on the maximal cliques of the graph of Figure 6. -/
private noncomputable def cliqueTree7 : SimpleGraph (MaxClique figure6) :=
  indexTree.map cliqueEquiv.toEmbedding

private theorem cliqueTree7_adj {i j : Fin 5} :
    cliqueTree7.Adj (cliqueEquiv i) (cliqueEquiv j) ↔ indexTree.Adj i j :=
  SimpleGraph.map_adj_apply

private theorem isCliqueTree_cliqueTree7 : IsCliqueTree figure6 cliqueTree7 := by
  have hT : cliqueTree7.IsTree :=
    (SimpleGraph.Iso.map cliqueEquiv indexTree).isTree_iff.1 indexTree_isTree
  refine ⟨hT, fun v => ⟨?_, hT.isAcyclic.induce _⟩⟩
  -- Each of these sets of nodes has a shallowest node, and contains the parents of the others.
  have h : ∀ v : Fin 8, ∃ t, v ∈ figure6Clique t ∧ ∀ i, v ∈ figure6Clique i → i ≠ t →
      ∃ j, v ∈ figure6Clique j ∧ j.val < i.val ∧ indexTree.Adj j i := by decide
  obtain ⟨t, ht, hi⟩ := h v
  refine connected_of_rank (fun K => (cliqueEquiv.symm K.1).val) ⟨cliqueEquiv t, ht⟩ ?_
  rintro ⟨K, hK⟩ hne
  obtain ⟨i, rfl⟩ := cliqueEquiv.surjective K
  obtain ⟨j, hj, hji, hadj⟩ := hi i hK (by rintro rfl; exact hne rfl)
  exact ⟨⟨cliqueEquiv j, hj⟩, by simpa using hji, cliqueTree7_adj.2 hadj⟩

/-- The tree of Figure 7, rooted at `K_1`. -/
private noncomputable def rootedTree7 : RootedCliqueTree figure6 :=
  ⟨cliqueTree7, isCliqueTree_cliqueTree7, cliqueEquiv 0⟩

/-- The pairs of an ancestor and a descendant in the tree of Figure 7. -/
private def ancestorFinset7 : Finset (Fin 5 × Fin 5) :=
  {(0, 0), (0, 1), (1, 1), (0, 2), (1, 2), (2, 2), (0, 3), (3, 3), (0, 4), (3, 4), (4, 4)}

private theorem adj01 : indexTree.Adj 0 1 := by decide
private theorem adj12 : indexTree.Adj 1 2 := by decide
private theorem adj03 : indexTree.Adj 0 3 := by decide
private theorem adj34 : indexTree.Adj 3 4 := by decide

/-- The paths from the root of the tree of Figure 7. -/
private theorem exists_path_indexTree (j : Fin 5) :
    ∃ q : indexTree.Walk 0 j, q.IsPath ∧ ∀ i, i ∈ q.support ↔ (i, j) ∈ ancestorFinset7 := by
  match j with
  | 0 => exact ⟨.nil, by simp, by decide⟩
  | 1 => exact ⟨.cons adj01 .nil, .mk' (by decide), by decide⟩
  | 2 => exact ⟨.cons adj01 (.cons adj12 .nil), .mk' (by decide), by decide⟩
  | 3 => exact ⟨.cons adj03 .nil, .mk' (by decide), by decide⟩
  | 4 => exact ⟨.cons adj03 (.cons adj34 .nil), .mk' (by decide), by decide⟩

private theorem isAncestor_rootedTree7 {i j : Fin 5} :
    rootedTree7.IsAncestor (cliqueEquiv i) (cliqueEquiv j) ↔ (i, j) ∈ ancestorFinset7 := by
  obtain ⟨q, hq, hqs⟩ := exists_path_indexTree j
  let f : indexTree →g rootedTree7.tree := (SimpleGraph.Iso.map cliqueEquiv indexTree).toHom
  have hf : ∀ i, f i = cliqueEquiv i := fun _ => rfl
  have hq' : (q.map f).IsPath := hq.map cliqueEquiv.injective
  have hmem : cliqueEquiv i ∈ (q.map f).support ↔ (i, j) ∈ ancestorFinset7 := by
    rw [← hqs, SimpleGraph.Walk.support_map, List.mem_map]
    exact ⟨fun ⟨x, hx, hxi⟩ => cliqueEquiv.injective hxi ▸ hx, fun hi => ⟨i, hi, rfl⟩⟩
  rw [← hmem]
  constructor
  · rintro ⟨p, hp, hi⟩
    rwa [(rootedTree7.isCliqueTree.isTree.existsUnique_path _ _).unique hq' hp]
  · exact fun hi => ⟨q.map f, hq', hi⟩

/-- The labeled arcs of Figure 8, as a finite set. -/
private def arcFinset8 : Finset (Fin 5 × Fin 5 × Fin 8) :=
  {(0, 1, 1), (0, 1, 2), (0, 2, 1), (1, 2, 1), (1, 2, 3), (0, 3, 0), (3, 4, 5)}

private theorem arc_rootedTree7 {i j : Fin 5} {v : Fin 8} :
    rootedTree7.Arc v (cliqueEquiv i) (cliqueEquiv j) ↔ (i, j, v) ∈ figure8Arcs := by
  have h : ∀ i j v, (((i, j) ∈ ancestorFinset7 ∧ i ≠ j) ∧ v ∈ cliqueFinset6 i ∧
      v ∈ cliqueFinset6 j) ↔ (i, j, v) ∈ arcFinset8 := by decide
  have h' : (i, j, v) ∈ figure8Arcs ↔ (i, j, v) ∈ arcFinset8 := by
    simp [figure8Arcs, arcFinset8]
  rw [h', ← h, RootedCliqueTree.Arc, RootedCliqueTree.IsProperAncestor, isAncestor_rootedTree7,
    cliqueEquiv_val, cliqueEquiv_val, mem_figure6Clique, mem_figure6Clique,
    cliqueEquiv.injective.ne_iff]

/-! ### The claims on the Example -/

/-- **The Example** (`ex:6`). The graph of Figure 6 is chordal, connected, and its maximal cliques
are `K_1, …, K_5`. It is chordal by Theorem 3.8, as the tree of Figure 7 is a clique tree. -/
theorem figure6_spec : figure6.Connected ∧ IsChordal figure6 ∧
    Function.Injective figure6Clique ∧
      ∀ K, Maximal figure6.IsClique K ↔ ∃ i, K = figure6Clique i :=
  ⟨figure6_connected, (theorem3_8 figure6).1.2 ⟨cliqueTree7, isCliqueTree_cliqueTree7⟩,
    fun _ _ h => eq_of_figure6Clique_subset h.subset, maximal_isClique_figure6_iff⟩

/-- **The Example** (`ex:6`), Figures 7 and 8. The tree of Figure 7 is a clique tree as in Theorem
3.8, rooted at `K_1`, and Figure 8 depicts its multigraph `H`. -/
theorem figure7_spec : ∃ T : RootedCliqueTree figure6, T.root.1 = figure6Clique 0 ∧
    (∀ K₁ K₂, T.tree.Adj K₁ K₂ ↔ ∃ i j, K₁.1 = figure6Clique i ∧ K₂.1 = figure6Clique j ∧
      ((i, j) ∈ figure7Arcs ∨ (j, i) ∈ figure7Arcs)) ∧
    ∀ v K₁ K₂, T.Arc v K₁ K₂ ↔ ∃ i j, K₁.1 = figure6Clique i ∧ K₂.1 = figure6Clique j ∧
      (i, j, v) ∈ figure8Arcs := by
  have hval : ∀ {i j : Fin 5}, (cliqueEquiv i).1 = figure6Clique j ↔ i = j := fun {i j} =>
    ⟨fun h => eq_of_figure6Clique_subset h.subset, fun h => h ▸ rfl⟩
  refine ⟨rootedTree7, rfl, fun K₁ K₂ => ?_, fun v K₁ K₂ => ?_⟩
  · obtain ⟨i, rfl⟩ := cliqueEquiv.surjective K₁
    obtain ⟨j, rfl⟩ := cliqueEquiv.surjective K₂
    simp only [hval, mem_figure7Arcs]
    exact cliqueTree7_adj.trans ⟨fun h => ⟨i, j, rfl, rfl, h⟩, fun ⟨_, _, hi, hj, h⟩ => by
      subst hi hj; exact h⟩
  · obtain ⟨i, rfl⟩ := cliqueEquiv.surjective K₁
    obtain ⟨j, rfl⟩ := cliqueEquiv.surjective K₂
    simp only [hval]
    exact arc_rootedTree7.trans ⟨fun h => ⟨i, j, rfl, rfl, h⟩, fun ⟨_, _, hi, hj, h⟩ => by
      subst hi hj; exact h⟩

/-- **Section 3, after Lemma 3.9** (`text:3-share`). The other direction of Lemma 3.9 does not
necessarily hold: two maximal cliques that share a vertex need not be adjacent. In the Example,
`K_1` and `K_3` share the vertex 2. -/
theorem share_vertex_not_adj : ∃ (T : SimpleGraph (MaxClique figure6)) (K₁ K₂ : MaxClique figure6),
    IsCliqueTree figure6 T ∧ K₁ ≠ K₂ ∧ (K₁.1 ∩ K₂.1).Nonempty ∧ ¬ T.Adj K₁ K₂ :=
  ⟨cliqueTree7, cliqueEquiv 0, cliqueEquiv 2, isCliqueTree_cliqueTree7,
    cliqueEquiv.injective.ne (by decide),
    ⟨1, (mem_figure6Clique (i := 0)).2 (by decide), (mem_figure6Clique (i := 2)).2 (by decide)⟩,
    fun h => absurd (cliqueTree7_adj.1 h) (by decide)⟩

/-- **Section 3, before Lemma 3.16** (`text:3-overlap`). The sets `E_3` and `E_4` are not disjoint,
so some edges play both roles. In the Example, with the tree of Figure 7, the edge `(1, 2)` is in
both. -/
theorem edges_overlap : ∃ T : RootedCliqueTree figure6, T.root.1 = figure6Clique 0 ∧
    s(0, 1) ∈ T.edges₃ ∩ T.edges₄ := by
  let T := rootedTree7
  have hc := figure6_connected
  -- The vertex 1 of the paper is the leader of `R = K_1`.
  have hR : T.IsLeader T.root 0 :=
    ⟨fun _ => ⟨(mem_figure6Clique (i := 0)).2 (by decide), fun v _ => Fin.zero_le v⟩,
      fun h => absurd rfl h⟩
  have hR' : ¬ T.IsLeader T.root 1 := fun h => absurd (h.unique hR) (by decide)
  have hK : cliqueEquiv 1 ≠ T.root := cliqueEquiv.injective.ne (by decide)
  have h₁ : (1 : Fin 8) ∈ T.root.1 := (mem_figure6Clique (i := 0)).2 (by decide)
  have h₁' : (1 : Fin 8) ∈ (cliqueEquiv 1).1 := (mem_figure6Clique (i := 1)).2 (by decide)
  -- The vertex 2 of the paper is the leader of `K_2`, whose supplier is `K_1`.
  have harc : T.Arc 1 T.root (cliqueEquiv 1) := ⟨⟨T.root_isAncestor _, hK.symm⟩, h₁, h₁'⟩
  have hp : 0 + 1 = T.pathLength (cliqueEquiv 1) :=
    le_antisymm (T.pathLength_pos hc hK) (RootedCliqueTree.pathLength_le_of_arc (n := 0) rfl harc)
  have hL : T.IsLeader (cliqueEquiv 1) 1 := by
    refine ⟨fun h => absurd h hK, fun _ => ⟨⟨(T.root, 1), ⟨⟨harc, 0, rfl, hp⟩, fun b _ => ?_⟩, rfl⟩,
      ?_⟩⟩
    · rw [T.depth_root]
      exact Nat.zero_le _
    · rintro _ ⟨b, hb, rfl⟩
      have h : ∀ v ∈ cliqueFinset6 1, 1 ≤ v := by decide
      exact h _ ((mem_figure6Clique (i := 1)).1 hb.1.1.2.2)
  obtain ⟨S, hS, -⟩ := T.existsUnique_isSupplier hc (cliqueEquiv 1)
  obtain rfl := hS.eq_root_of_mem hc h₁ h₁'
  have hC : T.IsShallowest 1 T.root :=
    ⟨h₁, fun K _ => by rw [T.depth_root]; exact Nat.zero_le _⟩
  exact ⟨T, rfl, ⟨1, T.root, 0, hR', hC, hR, Sym2.eq_swap⟩,
    ⟨cliqueEquiv 1, T.root, 0, 1, hL, hR', hS, hR, rfl⟩⟩

end Peleg1989
