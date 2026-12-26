module

public import Peleg1989.Section3.CliqueTree

/-! # Section 3: a rooted clique tree with numbered nodes

The maximal cliques of a rooted clique tree are numbered `K 0, …, K (m - 1)`, the root first and
every other node after its parent, and `path i` lists the numbers of the proper ancestors of `K i`,
from the root on. This module expresses the notions of Section 3 (ancestors, depth, the lengths
`p(K)`, leaders, suppliers, shallowest cliques) by the numbers. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*} {G : SimpleGraph V}

/-- The maximal cliques of `T` are numbered by `K 0, …, K (m - 1)`, the root is `K 0`, and the
proper ancestors of `K i`, from the root on, have the numbers in the list `path i`. -/
structure RootedCliqueTree.IsNumbered (T : RootedCliqueTree G) (m : ℕ) (K : ℕ → MaxClique G)
    (path : ℕ → List ℕ) : Prop where
  root : T.root = K 0
  injective : ∀ i < m, ∀ j < m, K i = K j → i = j
  surjective : ∀ A, ∃ i < m, K i = A
  path_zero : path 0 = []
  parent : ∀ i < m, 0 < i → ∃ j < i, path i = path j ++ [j] ∧ T.tree.Adj (K j) (K i)

namespace RootedCliqueTree.IsNumbered

variable {T : RootedCliqueTree G} {m : ℕ} {K : ℕ → MaxClique G} {path : ℕ → List ℕ}

/-- A proper ancestor of `K i` has a smaller number and a shorter path to the root. -/
theorem lt_of_mem_path (h : T.IsNumbered m K path) :
    ∀ i < m, ∀ j ∈ path i, j < i ∧ (path j).length < (path i).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi j hj
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [h.path_zero] at hj
    · obtain ⟨k, hk, hpath, -⟩ := h.parent i hi h0
      rw [hpath] at hj ⊢
      rw [List.length_append, List.length_singleton]
      rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨h₁, h₂⟩ := ih k hk (hk.trans hi) j hj
        exact ⟨h₁.trans hk, by omega⟩
      · obtain rfl := List.mem_singleton.1 hj
        exact ⟨hk, by omega⟩

/-- The ancestors are listed by increasing depth. -/
theorem pairwise_path (h : T.IsNumbered m K path) :
    ∀ i < m, (path i).Pairwise fun j k => (path j).length < (path k).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [h.path_zero]
    · obtain ⟨k, hk, hpath, -⟩ := h.parent i hi h0
      rw [hpath, List.pairwise_append]
      refine ⟨ih k hk (hk.trans hi), List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      obtain rfl := List.mem_singleton.1 hb
      exact (h.lt_of_mem_path _ (hk.trans hi) a ha).2

/-- The path of the tree from the root to `K i`. -/
theorem exists_isPath (h : T.IsNumbered m K path) :
    ∀ i < m, ∃ p : T.tree.Walk (K 0) (K i), p.IsPath ∧ p.support = (path i ++ [i]).map K := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact ⟨.nil, .nil, by simp [h.path_zero]⟩
    · obtain ⟨k, hk, hpath, hadj⟩ := h.parent i hi h0
      obtain ⟨p, hp, hsupp⟩ := ih k hk (hk.trans hi)
      refine ⟨p.concat hadj, hp.concat (fun hmem => ?_) hadj, ?_⟩
      · rw [hsupp, ← hpath] at hmem
        obtain ⟨j, hj, hj'⟩ := List.mem_map.1 hmem
        have hji := (h.lt_of_mem_path i hi j hj).1
        exact hji.ne (h.injective j (hji.trans hi) i hi hj')
      · rw [SimpleGraph.Walk.support_concat, hsupp, ← hpath]
        simp

/-- The ancestors of `K i` have the numbers in `path i`, and `i`. -/
theorem isAncestor_iff (h : T.IsNumbered m K path) {i : ℕ} (hi : i < m) {A : MaxClique G} :
    T.IsAncestor A (K i) ↔ ∃ j ∈ path i ++ [i], K j = A := by
  obtain ⟨p, hp, hsupp⟩ := h.exists_isPath i hi
  rw [IsAncestor, h.root]
  constructor
  · rintro ⟨q, hq, hA⟩
    rw [(T.isCliqueTree.isTree.existsUnique_path _ _).unique hq hp, hsupp] at hA
    exact List.mem_map.1 hA
  · exact fun hA => ⟨p, hp, hsupp ▸ List.mem_map.2 hA⟩

/-- The proper ancestors of `K i` have the numbers in `path i`. -/
theorem isProperAncestor_iff (h : T.IsNumbered m K path) {i : ℕ} (hi : i < m) {A : MaxClique G} :
    T.IsProperAncestor A (K i) ↔ ∃ j ∈ path i, K j = A := by
  rw [IsProperAncestor, h.isAncestor_iff hi]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hne⟩
    rcases List.mem_append.1 hj with hj | hj
    · exact ⟨j, hj, rfl⟩
    · exact absurd (congrArg K (List.mem_singleton.1 hj)) hne
  · rintro ⟨j, hj, rfl⟩
    have hji := (h.lt_of_mem_path i hi j hj).1
    exact ⟨⟨j, List.mem_append_left _ hj, rfl⟩,
      fun he => hji.ne (h.injective j (hji.trans hi) i hi he)⟩

/-- The depth of `K i` is the length of `path i`. -/
theorem depth_eq (h : T.IsNumbered m K path) {i : ℕ} (hi : i < m) :
    T.depth (K i) = (path i).length := by
  obtain ⟨p, hp, hsupp⟩ := h.exists_isPath i hi
  obtain ⟨q, hq, hq'⟩ := T.isCliqueTree.isTree.connected.exists_path_of_dist (K 0) (K i)
  have hlen := congrArg List.length hsupp
  rw [SimpleGraph.Walk.length_support, List.length_map, List.length_append,
    List.length_singleton] at hlen
  rw [depth, h.root, ← hq', (T.isCliqueTree.isTree.existsUnique_path _ _).unique hq hp]
  omega

/-- The root has the number 0. -/
theorem eq_root_iff (h : T.IsNumbered m K path) {i : ℕ} (hi : i < m) : K i = T.root ↔ i = 0 := by
  rw [h.root]
  exact ⟨h.injective i hi 0 (by omega), fun h0 => h0 ▸ rfl⟩

/-- The arcs of `H` to `K i`. -/
theorem arc_iff (h : T.IsNumbered m K path) {i : ℕ} (hi : i < m) {A : MaxClique G} {v : V} :
    T.Arc v A (K i) ↔ ∃ j ∈ path i, K j = A ∧ v ∈ (K j).1 ∧ v ∈ (K i).1 := by
  rw [Arc, h.isProperAncestor_iff hi]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h₁, h₂⟩
    exact ⟨j, hj, rfl, h₁, h₂⟩
  · rintro ⟨j, hj, rfl, h₁, h₂⟩
    exact ⟨⟨j, hj, rfl⟩, h₁, h₂⟩

/-! ### The lengths of the shortest paths in `H` -/

private theorem hasWalk_succ_right {α : Type*} {D : Digraph α} {n : ℕ} {u v : α} :
    HasWalk D (n + 1) u v ↔ ∃ w, HasWalk D n u w ∧ D.Adj w v := by
  induction n generalizing u with
  | zero => simp [HasWalk]
  | succ n ih =>
    rw [HasWalk]
    constructor
    · rintro ⟨w, huw, hw⟩
      obtain ⟨x, hx, hxv⟩ := ih.1 hw
      exact ⟨x, ⟨w, huw, hx⟩, hxv⟩
    · rintro ⟨x, ⟨w, huw, hw⟩, hxv⟩
      exact ⟨w, huw, ih.2 ⟨x, hw, hxv⟩⟩

/-- The numbers `P i` are the lengths `p(K i)` if they satisfy the recursion of the shortest paths:
`P 0 = 0`, and `P i` is one more than the least `P j` for an arc of `H` from `K j` to `K i`. -/
theorem pathLength_eq (h : T.IsNumbered m K path) {P : ℕ → ℕ} (h0 : P 0 = 0)
    (hP : ∀ i < m, 0 < i → (∃ j ∈ path i, ((K j).1 ∩ (K i).1).Nonempty ∧ P i = P j + 1) ∧
      ∀ j ∈ path i, ((K j).1 ∩ (K i).1).Nonempty → P i ≤ P j + 1) {i : ℕ} (hi : i < m) :
    T.pathLength (K i) = P i := by
  have hle : ∀ i < m, HasWalk T.arcGraph (P i) T.root (K i) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [h0]
        exact h.root
      · obtain ⟨j, hj, ⟨v, hv, hv'⟩, hPj⟩ := (hP i hi hpos).1
        have hji := (h.lt_of_mem_path i hi j hj).1
        rw [hPj]
        exact hasWalk_succ_right.2 ⟨K j, ih j hji (hji.trans hi),
          v, (h.arc_iff hi).2 ⟨j, hj, rfl, hv, hv'⟩⟩
  have hge : ∀ n, ∀ i < m, HasWalk T.arcGraph n T.root (K i) → P i ≤ n := by
    intro n
    induction n with
    | zero =>
      intro i hi hw
      rw [(h.eq_root_iff hi).1 (show T.root = K i from hw).symm, h0]
    | succ n ih =>
      intro i hi hw
      obtain ⟨A, hA, v, hv⟩ := hasWalk_succ_right.1 hw
      obtain ⟨j, hj, rfl, hv, hv'⟩ := (h.arc_iff hi).1 hv
      have hji := (h.lt_of_mem_path i hi j hj).1
      exact ((hP i hi (by omega)).2 j hj ⟨v, hv, hv'⟩).trans
        (Nat.add_le_add_right (ih j (hji.trans hi) hA) 1)
  exact le_antisymm (Nat.sInf_le (hle i hi))
    (le_csInf ⟨_, hle i hi⟩ fun n hn => hge n i hi hn)

/-! ### Leaders, suppliers and shallowest cliques -/

section

variable {P : ℕ → ℕ}

/-- The arcs of `A_f(K i)`: those from a proper ancestor `K j` with `p(K j) + 1 = p(K i)`. -/
theorem mem_finalArcs_iff [Finite V] (h : T.IsNumbered m K path) (hc : G.Connected)
    (hP : ∀ i < m, T.pathLength (K i) = P i) {i : ℕ} (hi : i < m) {A : MaxClique G} {v : V} :
    (A, v) ∈ T.finalArcs (K i) ↔
      ∃ j ∈ path i, K j = A ∧ v ∈ (K j).1 ∧ v ∈ (K i).1 ∧ P j + 1 = P i := by
  have hdist : ∀ {A : MaxClique G} {n : ℕ}, HasWalk T.arcGraph n T.root A → T.pathLength A ≤ n :=
    fun hw => Nat.sInf_le hw
  have hattained (A : MaxClique G) : HasWalk T.arcGraph (T.pathLength A) T.root A :=
    Nat.sInf_mem (s := {n | HasWalk T.arcGraph n T.root A}) (T.reaches_root hc A)
  rw [finalArcs, Set.mem_ofPred_eq, h.arc_iff hi, hP i hi]
  constructor
  · rintro ⟨⟨j, hj, rfl, hv, hv'⟩, n, hn, hn'⟩
    have hji := (h.lt_of_mem_path i hi j hj).1
    have h₁ : P j ≤ n := hP j (hji.trans hi) ▸ hdist hn
    have h₂ : HasWalk T.arcGraph (T.pathLength (K j) + 1) T.root (K i) :=
      hasWalk_succ_right.2 ⟨K j, hattained (K j),
        v, (h.arc_iff hi).2 ⟨j, hj, rfl, hv, hv'⟩⟩
    have h₃ := hdist h₂
    rw [hP i hi, hP j (hji.trans hi)] at h₃
    exact ⟨j, hj, rfl, hv, hv', by omega⟩
  · rintro ⟨j, hj, rfl, hv, hv', hPj⟩
    have hji := (h.lt_of_mem_path i hi j hj).1
    exact ⟨⟨j, hj, rfl, hv, hv'⟩, P j,
      hP j (hji.trans hi) ▸ hattained (K j), hPj⟩

/-- The leader of the root is its least vertex. -/
theorem isLeader_root [LinearOrder V] (h : T.IsNumbered m K path) {v : V}
    (hv : IsLeast (K 0).1 v) : T.IsLeader (K 0) v :=
  ⟨fun _ => hv, fun hne => absurd h.root.symm hne⟩

/-- The leader of a node `K i` other than the root is the least common vertex of `K i` and `K t`,
where `K t` is the shallowest tail of a final arc of a shortest path from the root to `K i`. -/
theorem isLeader_of_isLeast [Finite V] [LinearOrder V] (h : T.IsNumbered m K path)
    (hc : G.Connected) (hP : ∀ i < m, T.pathLength (K i) = P i) {i t : ℕ} (hi : i < m)
    (h0 : 0 < i) (ht : t ∈ path i) (hPt : P t + 1 = P i)
    (hmin : ∀ j ∈ path i, ((K j).1 ∩ (K i).1).Nonempty → P j + 1 = P i →
      j = t ∨ (path t).length < (path j).length) {v : V}
    (hv : IsLeast ((K t).1 ∩ (K i).1) v) : T.IsLeader (K i) v := by
  have hdepth : ∀ j ∈ path i, T.depth (K j) = (path j).length := fun j hj =>
    h.depth_eq ((h.lt_of_mem_path i hi j hj).1.trans hi)
  refine ⟨fun he => absurd ((h.eq_root_iff hi).1 he) h0.ne', fun _ => ⟨?_, ?_⟩⟩
  · refine ⟨(K t, v), ⟨(h.mem_finalArcs_iff hc hP hi).2 ⟨t, ht, rfl, hv.1.1, hv.1.2, hPt⟩, ?_⟩, rfl⟩
    rintro ⟨A, w⟩ hw
    obtain ⟨j, hj, rfl, hw₁, hw₂, hPj⟩ := (h.mem_finalArcs_iff hc hP hi).1 hw
    rw [hdepth t ht, hdepth j hj]
    rcases hmin j hj ⟨w, hw₁, hw₂⟩ hPj with rfl | hlt
    exacts [le_rfl, hlt.le]
  · rintro _ ⟨⟨A, w⟩, ⟨hw, hwmin⟩, rfl⟩
    obtain ⟨j, hj, rfl, hw₁, hw₂, hPj⟩ := (h.mem_finalArcs_iff hc hP hi).1 hw
    have hle := hwmin (K t, v)
      ((h.mem_finalArcs_iff hc hP hi).2 ⟨t, ht, rfl, hv.1.1, hv.1.2, hPt⟩)
    rw [hdepth t ht, hdepth j hj] at hle
    rcases hmin j hj ⟨w, hw₁, hw₂⟩ hPj with rfl | hlt
    · exact hv.2 ⟨hw₁, hw₂⟩
    · omega

/-- The supplier of a node `K i` other than the root is the deepest proper ancestor `K s` with
`P s < P i`. -/
theorem isSupplier_of_deepest (h : T.IsNumbered m K path)
    (hP : ∀ i < m, T.pathLength (K i) = P i) {i s : ℕ} (hi : i < m) (h0 : 0 < i) (hs : s ∈ path i)
    (hPs : P s < P i)
    (hmax : ∀ j ∈ path i, P j < P i → j = s ∨ (path j).length < (path s).length) :
    T.IsSupplier (K i) (K s) := by
  have hlt : ∀ j ∈ path i, j < m := fun j hj => (h.lt_of_mem_path i hi j hj).1.trans hi
  refine ⟨fun he => absurd ((h.eq_root_iff hi).1 he) h0.ne', fun _ =>
    ⟨((h.isProperAncestor_iff hi).2 ⟨s, hs, rfl⟩).1, ?_, fun A hA hPA => ?_⟩⟩
  · rwa [hP i hi, hP s (hlt s hs)]
  · obtain ⟨j, hj, rfl⟩ := (h.isAncestor_iff hi).1 hA
    rcases List.mem_append.1 hj with hj | hj
    · rw [hP i hi, hP j (hlt j hj)] at hPA
      rw [h.depth_eq (hlt j hj), h.depth_eq (hlt s hs)]
      rcases hmax j hj hPA with rfl | hlt
      exacts [le_rfl, hlt.le]
    · rw [List.mem_singleton.1 hj] at hPA
      exact absurd hPA (lt_irrefl _)

/-- The first node that contains `w` is the shallowest one, if every node `K i` that has a vertex in
common with an earlier node shares this vertex with its parent. -/
theorem isShallowest_of_first (h : T.IsNumbered m K path)
    (hcommon : ∀ i < m, ∀ k < i, ∀ w, w ∈ (K i).1 → w ∈ (K k).1 → ∃ j ∈ path i, w ∈ (K j).1)
    {w : V} {i : ℕ} (hi : i < m) (hw : w ∈ (K i).1) (hfirst : ∀ k < i, w ∉ (K k).1) :
    T.IsShallowest w (K i) := by
  refine ⟨hw, fun A hA => ?_⟩
  obtain ⟨k, hk, rfl⟩ := h.surjective A
  rw [h.depth_eq hi, h.depth_eq hk]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_trichotomy k i with hki | rfl | hki
    · exact absurd hA (hfirst k hki)
    · exact le_rfl
    · obtain ⟨j, hj, hwj⟩ := hcommon k hk i hki w hA hw
      obtain ⟨hjk, hlen⟩ := h.lt_of_mem_path k hk j hj
      exact (ih j hjk (hjk.trans hk) hwj).trans hlen.le

end

end RootedCliqueTree.IsNumbered

end Peleg1989
