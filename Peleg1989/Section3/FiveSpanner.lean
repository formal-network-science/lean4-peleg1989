module

public import Mathlib.Data.Set.Card.Arithmetic
public import Peleg1989.Basic.Chordal.Simplicial
public import Peleg1989.External.Golumbic1980.Chordal
public import Peleg1989.Section3.CliqueTree

/-! # Section 3: the 5-spanner of a chordal graph

The edge sets `E_3` and `E_4`, Lemmas 3.16 and 3.17 and Theorem 3.18. `Peleg1989.Section3.Algorithm`
constructs the spanner in polynomial time. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*} [LinearOrder V] {G : SimpleGraph V}

namespace RootedCliqueTree

variable (T : RootedCliqueTree G)

/-- The edges `E_3`: for every vertex `w ≠ v_R`, the edge `(w, v_{C(w)})`. -/
def edges₃ : Set (Sym2 V) :=
  {e | ∃ w K v, ¬ T.IsLeader T.root w ∧ T.IsShallowest w K ∧ T.IsLeader K v ∧ e = s(w, v)}

/-- The edges `E_4`: for every maximal clique `K` such that `v_K ≠ v_R`, the edge
`(v_{s(K)}, v_K)`. -/
def edges₄ : Set (Sym2 V) :=
  {e | ∃ K S u v, T.IsLeader K v ∧ ¬ T.IsLeader T.root v ∧ T.IsSupplier K S ∧ T.IsLeader S u ∧
    e = s(u, v)}

/-- The graph `G' = (V, E_3 ∪ E_4)`. -/
def fiveSpanner : SimpleGraph V := SimpleGraph.fromEdgeSet (T.edges₃ ∪ T.edges₄)

/-- **Section 3, the edges of `E_4`** (`text:3-e4`). It follows from Lemma 3.14 that the edges of
`E_4` exist in the graph `G`; so do those of `E_3`, and no pair of these sets is a loop. -/
theorem edges_subset [Finite V] (hc : G.Connected) : T.edges₃ ∪ T.edges₄ ⊆ G.edgeSet := by
  rintro e (⟨w, K, v, hw, hK, hv, rfl⟩ | ⟨K, S, u, v, hv, hvR, hS, hu, rfl⟩)
  · refine K.adj hK.1 hv.mem fun (h : w = v) => ?_
    subst h
    have hKR : K ≠ T.root := by rintro rfl; exact hw hv
    -- The leader of `K = C(w)` belongs to the supplier of `K`, which is shallower.
    obtain ⟨S, hS, -⟩ := T.existsUnique_isSupplier hc K
    exact absurd (hK.2 S (T.lemma3_14 hc hv hS).1) (not_le.2 (hS.isProperAncestor hKR).depth_lt)
  · obtain ⟨hvS, hne⟩ := T.lemma3_14 hc hv hS
    refine S.adj hu.mem hvS fun (h : u = v) => ?_
    subst h
    exact hne (by rintro rfl; exact hvR hu) hu

/-- The graph `G'` is a subgraph of `G`. -/
theorem fiveSpanner_le [Finite V] (hc : G.Connected) : T.fiveSpanner ≤ G := by
  intro a b hab
  rw [fiveSpanner, SimpleGraph.fromEdgeSet_adj] at hab
  exact T.edges_subset hc hab.1

/-- **Lemma 3.16** (`lem:3.16`). The graph `G' = (V, E_3 ∪ E_4)`, which is a subgraph of `G`, has at
most `2n - 2` edges: `|E_3| ≤ n - 1` and `|E_4| ≤ n - 1`. Departure from the paper: the paper counts
one edge of `E_4` for each `K ≠ R`. There is none when `v_K = v_R`, and the proof counts at most one.
-/
theorem lemma3_16 [Finite V] (hc : G.Connected) :
    T.fiveSpanner ≤ G ∧ T.edges₃.ncard ≤ Nat.card V - 1 ∧ T.edges₄.ncard ≤ Nat.card V - 1 ∧
      T.fiveSpanner.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  have := hc.nonempty
  choose C hC _ using fun w => T.existsUnique_isShallowest w
  choose L hL _ using T.existsUnique_isLeader hc
  choose S hS _ using T.existsUnique_isSupplier hc
  -- At most one edge of `E_3` for every vertex `w ≠ v_R`.
  have h₃ : T.edges₃.ncard ≤ Nat.card V - 1 := by
    have hsub : T.edges₃ ⊆ (fun w => s(w, L (C w))) '' {L T.root}ᶜ := by
      rintro e ⟨w, K, v, hw, hK, hv, rfl⟩
      obtain rfl := (T.existsUnique_isShallowest w).unique hK (hC w)
      obtain rfl := hv.unique (hL _)
      exact ⟨w, fun h => hw (h ▸ hL T.root), rfl⟩
    refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le).trans ?_)
    rw [Set.ncard_compl, Set.ncard_singleton]
  -- At most one edge of `E_4` for every maximal clique `K ≠ R`; by Theorem 3.8 the graph `G` is
  -- chordal, so it has at most `n` maximal cliques.
  have h₄ : T.edges₄.ncard ≤ Nat.card V - 1 := by
    have hsub : T.edges₄ ⊆ (fun K => s(L (S K), L K)) '' {T.root}ᶜ := by
      rintro e ⟨K, S', u, v, hv, hvR, hS', hu, rfl⟩
      obtain rfl := hS'.unique (hS K)
      obtain rfl := hv.unique (hL _)
      obtain rfl := hu.unique (hL _)
      exact ⟨K, fun h => hvR (h ▸ hL K), rfl⟩
    refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_image_le).trans ?_)
    rw [Set.ncard_compl, Set.ncard_singleton]
    exact Nat.sub_le_sub_right
      (External.Golumbic1980.card_maxClique_le ((theorem3_8 G).1.2 ⟨_, T.isCliqueTree⟩)) 1
  refine ⟨T.fiveSpanner_le hc, h₃, h₄, ?_⟩
  have h : T.fiveSpanner.edgeSet.ncard ≤ T.edges₃.ncard + T.edges₄.ncard := by
    rw [fiveSpanner, SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.ncard_le_ncard Set.sdiff_subset).trans (Set.ncard_union_le _ _)
  omega

/-- **Section 3, before Lemma 3.16** (`text:3-overlap`). The sets `E_3` and `E_4` are not disjoint,
so some edges play both roles: this holds as soon as `E_4` is not empty.

Proof: let `K` be a maximal clique of least depth with `v_K ≠ v_R`. The cliques `s(K)` and `C(v_K)`
are shallower than `K`, because `v_K ∈ s(K)` by Lemma 3.14, so that their leaders are `v_R`. The
edge `(v_R, v_K)` is then in `E_4` for `K`, and in `E_3` for the vertex `v_K`. -/
theorem edges₃_inter_edges₄_nonempty [Finite V] (hc : G.Connected) (h : T.edges₄.Nonempty) :
    (T.edges₃ ∩ T.edges₄).Nonempty := by
  obtain ⟨_, K₀, -, -, v₀, hv₀, hv₀R, -⟩ := h
  obtain ⟨K, ⟨v, hv, hvR⟩, hmin⟩ := Set.exists_min_image
    {K | ∃ v, T.IsLeader K v ∧ ¬ T.IsLeader T.root v} T.depth (Set.toFinite _) ⟨K₀, v₀, hv₀, hv₀R⟩
  have hshallow : ∀ {J : MaxClique G} {w : V}, T.depth J < T.depth K → T.IsLeader J w →
      T.IsLeader T.root w := fun hJ hw => by
    by_contra hwR
    exact absurd (hmin _ ⟨_, hw, hwR⟩) (not_le.2 hJ)
  have hKR : K ≠ T.root := by rintro rfl; exact hvR hv
  obtain ⟨S, hS, -⟩ := T.existsUnique_isSupplier hc K
  obtain ⟨C, hC, -⟩ := T.existsUnique_isShallowest v
  obtain ⟨u, hu, -⟩ := T.existsUnique_isLeader hc S
  obtain ⟨w, hw, -⟩ := T.existsUnique_isLeader hc C
  have hSK := (hS.isProperAncestor hKR).depth_lt
  have hCS := hC.2 S (T.lemma3_14 hc hv hS).1
  obtain rfl : u = w := (hshallow hSK hu).unique (hshallow (hCS.trans_lt hSK) hw)
  exact ⟨s(u, v), ⟨v, C, u, hvR, hC, hw, Sym2.eq_swap⟩, ⟨K, S, u, v, hv, hvR, hS, hu, rfl⟩⟩

/-- For any vertex `u`, either `u = v_{C(u)}` or the edge `(u, v_{C(u)})` is in `E_3`. -/
theorem eq_or_adj_of_isShallowest {u v : V} {K : MaxClique G} (hK : T.IsShallowest u K)
    (hv : T.IsLeader K v) : u = v ∨ T.fiveSpanner.Adj u v := by
  by_cases hu : T.IsLeader T.root u
  · -- `C(v_R) = R`.
    obtain rfl := (hK.isAncestor hu.mem).eq_root
    exact .inl (hu.unique hv)
  · rw [fiveSpanner, SimpleGraph.fromEdgeSet_adj]
    by_cases h : u = v
    · exact .inl h
    · exact .inr ⟨.inl ⟨u, K, v, hu, hK, hv, rfl⟩, h⟩

/-- For any maximal clique `K`, either `v_{s(K)} = v_K` or the edge `(v_{s(K)}, v_K)` is in `E_4`.

Departure from the paper: the paper refers to Lemma 3.14, which does not treat a clique `K ≠ R` with
`v_K = v_R`, for which `E_4` has no edge. Then `K` shares the vertex `v_R` with the root, so that
`s(K) = R` and the two leaders are identical. -/
theorem eq_or_adj_of_isSupplier [Finite V] (hc : G.Connected) {u v : V} {K S : MaxClique G}
    (hv : T.IsLeader K v) (hS : T.IsSupplier K S) (hu : T.IsLeader S u) :
    u = v ∨ T.fiveSpanner.Adj u v := by
  by_cases hvR : T.IsLeader T.root v
  · obtain rfl := hS.eq_root_of_mem hc hvR.mem hv.mem
    exact .inl (hu.unique hvR)
  · rw [fiveSpanner, SimpleGraph.fromEdgeSet_adj]
    by_cases h : u = v
    · exact .inl h
    · exact .inr ⟨.inr ⟨K, S, u, v, hv, hvR, hS, hu, rfl⟩, h⟩

omit [LinearOrder V] in
/-- The main step in the proof of Lemma 3.17, with `K_u = C(u)` and `K_w = C(w)`: if `K_u` is an
ancestor of `K_w`, the vertex `u` belongs to both, and `s(K_u) ≠ s(K_w)`, then `s(K_u)` is the
supplier of `s(K_w)`.

The proof follows the path `J_1, …, J_r` of the tree from `J_1 = s(K_u)` to `J_r = K_w`. Departure
from the paper: `J_q` is the first clique after `J_1` whose supplier is not `J_1`, while the paper
does not exclude `J_1`, whose supplier is another clique when it is not the root. The clique `J_2`
has the supplier `J_1`, by Corollary 3.13, since `K_u ≠ J_1`: otherwise `K_u = R`, and `K_w`, which
shares `u` with the root, would have the supplier `R = s(K_u)`. So `q > 2`, and `J_{q-1}` has the
supplier `J_1`. -/
theorem isSupplier_of_isSupplier_ne [Finite V] (hc : G.Connected) {u : V}
    {Kᵤ K_w Sᵤ S_w : MaxClique G} (h : T.IsAncestor Kᵤ K_w) (hu : u ∈ Kᵤ.1) (hu' : u ∈ K_w.1)
    (hSᵤ : T.IsSupplier Kᵤ Sᵤ) (hS_w : T.IsSupplier K_w S_w) (hne : Sᵤ ≠ S_w) :
    T.IsSupplier S_w Sᵤ := by
  classical
  have hT := T.isCliqueTree.isTree
  have hSK : T.IsAncestor Sᵤ K_w := hSᵤ.isAncestor.trans h
  obtain ⟨J, hJ, -⟩ := hT.connected.exists_path_of_dist Sᵤ K_w
  have hdepth : ∀ {i : ℕ}, i ≤ J.length → T.depth (J.getVert i) = T.depth Sᵤ + i := fun hi =>
    (RootedTree.getVert_ancestor hT (T.isAncestor_iff.1 hSK) hJ hi le_rfl).1
  have hanc : ∀ {i j : ℕ}, i ≤ j → j ≤ J.length → T.IsAncestor (J.getVert i) (J.getVert j) :=
    fun hij hj => T.isAncestor_iff.2
      (RootedTree.getVert_ancestor hT (T.isAncestor_iff.1 hSK) hJ hij hj).2
  have hroot : ∀ {i : ℕ}, 1 ≤ i → i ≤ J.length → J.getVert i ≠ T.root := by
    intro i hi hi' h'
    have := hdepth hi'
    rw [h', depth_root] at this
    omega
  -- `K_u` is a node `J_p` of the path.
  obtain ⟨p, hp, hpr⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
    ((RootedTree.mem_support_iff hT hJ).2 (RootedTree.between_of_ancestor hT
      (T.isAncestor_iff.1 hSᵤ.isAncestor) (T.isAncestor_iff.1 h)))
  have hKw : ¬ T.IsSupplier K_w Sᵤ := fun h' => hne (h'.unique hS_w)
  have hr : 1 ≤ J.length := by
    by_contra hr
    have hr : J.length = 0 := by omega
    obtain rfl : Sᵤ = K_w := SimpleGraph.Walk.eq_of_length_eq_zero hr
    exact hKw (hSᵤ.isAncestor.antisymm h ▸ hSᵤ)
  -- `J_q` is the first maximal clique of the path after `J_1` with `s(J_q) ≠ J_1`.
  have hex : ∃ q, 1 ≤ q ∧ q ≤ J.length ∧ ¬ T.IsSupplier (J.getVert q) Sᵤ :=
    ⟨J.length, hr, le_rfl, by rwa [SimpleGraph.Walk.getVert_length]⟩
  obtain ⟨hq₁, hqr, hq⟩ := Nat.find_spec hex
  have hmin : ∀ {i : ℕ}, 1 ≤ i → i < Nat.find hex → T.IsSupplier (J.getVert i) Sᵤ := by
    intro i hi hiq
    by_contra h'
    exact Nat.find_min hex hiq ⟨hi, by omega, h'⟩
  generalize Nat.find hex = q at hq₁ hqr hq hmin
  -- By Corollary 3.13, the nodes from `J_2` to `J_p` have the supplier `J_1`: hence `p < q`.
  have hcor : ∀ {i : ℕ}, 1 ≤ i → i ≤ p → T.IsSupplier (J.getVert i) Sᵤ := by
    intro i hi hip
    have hsup : T.IsSupplier (J.getVert p) Sᵤ := by rwa [hp]
    obtain ⟨h₁, h₂⟩ := T.corollary3_13 hc J hJ (hi.trans hip) hpr hsup
    exact (h₂.out ⟨le_rfl, hr, h₁⟩ ⟨hi.trans hip, hpr, hsup⟩ ⟨hi, hip⟩).2.2
  have hpq : p < q := lt_of_not_ge fun h' => hq (hcor hq₁ h')
  have hq₂ : q ≠ 1 := by
    rintro rfl
    obtain rfl : p = 0 := by omega
    rw [SimpleGraph.Walk.getVert_zero] at hp
    have hKR : Kᵤ = T.root := by
      by_contra hKR
      exact (hSᵤ.isProperAncestor hKR).2 hp
    exact hne ((hp.trans hKR).trans (hS_w.eq_root_of_mem hc (hKR ▸ hu) hu').symm)
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  -- `s(J_q) = J_{q-1}`: otherwise `s(J_q)` is also the supplier of `J_{q-1}`, by Corollary 3.13.
  have hsq : T.IsSupplier (J.getVert (m + 1)) (J.getVert m) := by
    obtain ⟨S, hS, -⟩ := T.existsUnique_isSupplier hc (J.getVert (m + 1))
    suffices hSm : S = J.getVert m by rwa [← hSm]
    by_contra hSm
    have hSlt := (hS.isProperAncestor (hroot hq₁ hqr)).depth_lt
    have hd₁ := hdepth hqr
    have hd₂ := hdepth (Nat.le_of_succ_le hqr)
    have hS' : T.IsAncestor S (J.getVert m) :=
      hS.isAncestor.chain (hanc (Nat.le_succ m) hqr) (by omega)
    obtain ⟨J', hJ', -⟩ := hT.connected.exists_path_of_dist S (J.getVert (m + 1))
    obtain ⟨i, hi, hir⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1
      ((RootedTree.mem_support_iff hT hJ').2 (RootedTree.between_of_ancestor hT
        (T.isAncestor_iff.1 hS') (T.isAncestor_iff.1 (hanc (Nat.le_succ m) hqr))))
    have hi₁ : 1 ≤ i := by
      rw [Nat.one_le_iff_ne_zero]
      rintro rfl
      exact hSm (by simpa using hi)
    have hend : T.IsSupplier (J'.getVert J'.length) S := by
      rwa [SimpleGraph.Walk.getVert_length]
    obtain ⟨h₁, h₂⟩ := T.corollary3_13 hc J' hJ' (hi₁.trans hir) le_rfl hend
    have h₃ := (h₂.out ⟨le_rfl, hi₁.trans hir, h₁⟩ ⟨hi₁.trans hir, le_rfl, hend⟩ ⟨hi₁, hir⟩).2.2
    rw [hi] at h₃
    exact hq (h₃.unique (hmin hm (Nat.lt_succ_self m)) ▸ hS)
  -- `u` occurs in `J_{q-1}`, by the subtree property.
  have hum : u ∈ (J.getVert m).1 := by
    refine IsAncestor.mem_of_mem (T := T) (K₁ := Kᵤ) (K₂ := K_w) ?_ ?_ hu hu'
    · rw [← hp]
      exact hanc (by omega) (by omega)
    · simpa using hanc (i := m) (j := J.length) (by omega) le_rfl
  -- `H` contains an arc from `J_{q-1}` to `J_r` with label `u`.
  have hmw : T.IsProperAncestor (J.getVert m) K_w := by
    refine ⟨by simpa using hanc (i := m) (j := J.length) (by omega) le_rfl, fun h' => ?_⟩
    have h₁ := hdepth (Nat.le_of_succ_le hqr)
    have h₂ := hdepth (le_refl J.length)
    rw [SimpleGraph.Walk.getVert_length] at h₂
    have h₃ := congrArg T.depth h'
    omega
  have hqw : T.IsAncestor (J.getVert (m + 1)) K_w := by simpa using hanc hqr le_rfl
  have h₁ : T.pathLength K_w ≤ T.pathLength (J.getVert m) + 1 :=
    T.pathLength_le_succ hc ⟨hmw, hum, hu'⟩
  have h₂ : T.pathLength (J.getVert m) < T.pathLength (J.getVert (m + 1)) :=
    (hsq.2 (hroot hq₁ hqr)).2.1
  have h₃ : T.pathLength (J.getVert (m + 1)) ≤ T.pathLength K_w := T.lemma3_11 hc hqw
  -- So `J_{q-1}` is the deepest ancestor of `J_r` with a smaller `p`: it is the supplier of `K_w`.
  have hsw : T.IsSupplier K_w (J.getVert m) := by
    refine ⟨fun h' => absurd h' hmw.ne_root, fun _ => ⟨hmw.1, by omega, fun K' hK' hlt => ?_⟩⟩
    by_contra hd
    have hd₁ := hdepth hqr
    have hd₂ := hdepth (Nat.le_of_succ_le hqr)
    have := T.lemma3_11 hc (hqw.chain hK' (by omega))
    omega
  rw [hS_w.unique hsw]
  exact hmin hm (Nat.lt_succ_self m)

omit [LinearOrder V] in
/-- If `K₁` is an ancestor of `K₂` with `p(K₁) = p(K₂)`, the two have the same supplier: by Lemma
3.11, no maximal clique from `K₁` down to `K₂` has a smaller `p`. -/
theorem IsSupplier.of_pathLength_eq [Finite V] (hc : G.Connected) {K₁ K₂ S : MaxClique G}
    (h : T.IsAncestor K₁ K₂) (hK : K₁ ≠ T.root) (hp : T.pathLength K₁ = T.pathLength K₂)
    (hS : T.IsSupplier K₁ S) : T.IsSupplier K₂ S := by
  obtain ⟨h₁, h₂, h₃⟩ := hS.2 hK
  refine ⟨fun h' => absurd (h' ▸ h).eq_root hK, fun _ => ⟨h₁.trans h, hp ▸ h₂, fun K' hK' hlt => ?_⟩⟩
  rcases le_total (T.depth K') (T.depth K₁) with hd | hd
  · exact h₃ K' (hK'.chain h hd) (hp ▸ hlt)
  · have := T.lemma3_11 hc (h.chain hK' hd)
    omega

omit [LinearOrder V] in
/-- A shorter proof of `isSupplier_of_isSupplier_ne`, which is not the paper's and which no other
proof uses. It needs Lemma 3.11 only, without the path `J_1, …, J_r` and Corollary 3.13. Since `u`
belongs to `K_u` and `K_w`, `p(K_u) ≤ p(K_w) ≤ p(K_u) + 1`. The suppliers differ, so that
`p(K_w) = p(K_u) + 1`. The supplier of `K_w` is then `K_u` or a descendant of `K_u` with the same `p`,
and its supplier is that of `K_u`. -/
theorem isSupplier_of_isSupplier_ne' [Finite V] (hc : G.Connected) {u : V}
    {Kᵤ K_w Sᵤ S_w : MaxClique G} (h : T.IsAncestor Kᵤ K_w) (hu : u ∈ Kᵤ.1) (hu' : u ∈ K_w.1)
    (hSᵤ : T.IsSupplier Kᵤ Sᵤ) (hS_w : T.IsSupplier K_w S_w) (hne : Sᵤ ≠ S_w) :
    T.IsSupplier S_w Sᵤ := by
  have hK : Kᵤ ≠ T.root := by
    rintro rfl
    exact hne ((hSᵤ.1 rfl).trans (hS_w.eq_root_of_mem hc hu hu').symm)
  have hKK : Kᵤ ≠ K_w := by
    rintro rfl
    exact hne (hSᵤ.unique hS_w)
  have h₁ : T.pathLength K_w ≤ T.pathLength Kᵤ + 1 := T.pathLength_le_succ hc ⟨⟨h, hKK⟩, hu, hu'⟩
  have h₂ : T.pathLength Kᵤ ≤ T.pathLength K_w := T.lemma3_11 hc h
  have h₃ : T.pathLength Kᵤ ≠ T.pathLength K_w := fun h' =>
    hne ((IsSupplier.of_pathLength_eq T hc h hK h' hSᵤ).unique hS_w)
  obtain ⟨h₄, h₅, h₆⟩ := hS_w.2 fun h' => hK (h' ▸ h).eq_root
  have h₇ : T.IsAncestor Kᵤ S_w := h.chain h₄ (h₆ Kᵤ h (by omega))
  have h₈ := T.lemma3_11 hc h₇
  exact IsSupplier.of_pathLength_eq T hc h₇ hK (by omega) hSᵤ

omit [LinearOrder V] in
/-- Vertices that are identical or adjacent are joined by a walk of length at most 1. -/
private theorem exists_walk_of_eq_or_adj {H : SimpleGraph V} {x y : V} (h : x = y ∨ H.Adj x y) :
    ∃ p : H.Walk x y, p.length ≤ 1 := by
  rcases h with rfl | h
  · exact ⟨.nil, by simp⟩
  · exact ⟨h.toWalk, by simp⟩

/-- **Lemma 3.17** (`lem:3.17`). The graph `G' = (V, E_3 ∪ E_4)` is a 5-spanner for `G`.

For an edge `(u, w)` of `G` with `d(C(u)) ≤ d(C(w))`, the spanner contains a path from `w` to
`v_{C(w)}`, to `v_{s(C(w))}`, to `v_{s(C(u))}`, to `v_{C(u)}`, to `u`, in which two consecutive
vertices are identical or connected by an edge of `E_3 ∪ E_4`. Departure from the paper: the paper
first closes the path when `u = v_{C(w)}` or `v_{C(u)} = v_{C(w)}`, and notes by Lemma 3.15 that
`v_{C(w)}` is not in `s(C(u))`. The rest of its argument uses none of these, and the path above
covers all cases. -/
theorem lemma3_17 [Finite V] (hc : G.Connected) : IsSpanner G T.fiveSpanner 5 := by
  rw [isSpanner_iff_walk (T.fiveSpanner_le hc)]
  have key : ∀ (u w : V) (Kᵤ K_w : MaxClique G), G.Adj u w → T.IsShallowest u Kᵤ →
      T.IsShallowest w K_w → T.depth Kᵤ ≤ T.depth K_w →
      ∃ p : T.fiveSpanner.Walk w u, p.length ≤ 5 := by
    intro u w Kᵤ K_w huw hu hw hd
    -- `u` and `w` occur together in a maximal clique, so `C(w)` is a descendant of `C(u)`.
    obtain ⟨K, huK, hwK⟩ := ((theorem3_8 G).2 u w huw.ne).2 huw
    have hanc : T.IsAncestor Kᵤ K_w := (hu.isAncestor huK).chain (hw.isAncestor hwK) hd
    have huw' : u ∈ K_w.1 := hanc.mem_of_mem (hw.isAncestor hwK) hu.1 huK
    obtain ⟨Sᵤ, hSᵤ, -⟩ := T.existsUnique_isSupplier hc Kᵤ
    obtain ⟨S_w, hS_w, -⟩ := T.existsUnique_isSupplier hc K_w
    obtain ⟨a, ha, -⟩ := T.existsUnique_isLeader hc Kᵤ
    obtain ⟨b, hb, -⟩ := T.existsUnique_isLeader hc K_w
    obtain ⟨a', ha', -⟩ := T.existsUnique_isLeader hc Sᵤ
    obtain ⟨b', hb', -⟩ := T.existsUnique_isLeader hc S_w
    -- The leaders of the two suppliers are identical or adjacent in the spanner.
    have hmid : a' = b' ∨ T.fiveSpanner.Adj a' b' := by
      by_cases hS : Sᵤ = S_w
      · subst hS
        exact .inl (ha'.unique hb')
      · exact T.eq_or_adj_of_isSupplier hc hb'
          (T.isSupplier_of_isSupplier_ne hc hanc hu.1 huw' hSᵤ hS_w hS) ha'
    obtain ⟨p₁, h₁⟩ := exists_walk_of_eq_or_adj (T.eq_or_adj_of_isShallowest hw hb)
    obtain ⟨p₂, h₂⟩ := exists_walk_of_eq_or_adj (T.eq_or_adj_of_isSupplier hc hb hS_w hb')
    obtain ⟨p₃, h₃⟩ := exists_walk_of_eq_or_adj hmid
    obtain ⟨p₄, h₄⟩ := exists_walk_of_eq_or_adj (T.eq_or_adj_of_isSupplier hc ha hSᵤ ha')
    obtain ⟨p₅, h₅⟩ := exists_walk_of_eq_or_adj (T.eq_or_adj_of_isShallowest hu ha)
    refine ⟨p₁.append (p₂.reverse.append (p₃.reverse.append (p₄.append p₅.reverse))), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  intro u w huw
  obtain ⟨Kᵤ, hu, -⟩ := T.existsUnique_isShallowest u
  obtain ⟨K_w, hw, -⟩ := T.existsUnique_isShallowest w
  rcases le_total (T.depth Kᵤ) (T.depth K_w) with hd | hd
  · obtain ⟨p, hp⟩ := key u w Kᵤ K_w huw hu hw hd
    exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact_mod_cast hp⟩
  · obtain ⟨p, hp⟩ := key w u K_w Kᵤ huw.symm hw hu hd
    exact ⟨p, by exact_mod_cast hp⟩

end RootedCliqueTree

omit [LinearOrder V] in
/-- Theorem 3.18 for a connected graph: Lemmas 3.16 and 3.17 for a clique tree of `G`, any root and
any numbering of the vertices. -/
private theorem exists_fiveSpanner_of_connected [Finite V] {G : SimpleGraph V} (hc : G.Connected)
    (hG : IsChordal G) : ∃ G', IsSpanner G G' 5 ∧ G'.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  let _ : LinearOrder V := LinearOrder.lift' (Finite.equivFin V) (Finite.equivFin V).injective
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨R, -⟩ := exists_maxClique_mem G v
  obtain ⟨tree, htree⟩ := (theorem3_8 G).1.1 hG
  let T : RootedCliqueTree G := ⟨tree, htree, R⟩
  exact ⟨T.fiveSpanner, T.lemma3_17 hc, (T.lemma3_16 hc).2.2.2⟩

omit [LinearOrder V] in
/-- **Theorem 3.18** (`thm:3.18`). Every `n`-vertex chordal graph `G = (V, E)` has a 5-spanner
`G' = (V, E')` with `O(n)` edges, at most `2n - 2`. If `G` is not connected, each component is
considered separately. -/
theorem theorem3_18 [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ G', IsSpanner G G' 5 ∧ G'.edgeSet.ncard ≤ 2 * Nat.card V - 2 := by
  classical
  have := Fintype.ofFinite G.ConnectedComponent
  choose H hH hcard using fun c : G.ConnectedComponent =>
    exists_fiveSpanner_of_connected (G := G.induce c.supp) c.connected_toSimpleGraph
      (isChordal_induce hG c.supp)
  let ι : ∀ c : G.ConnectedComponent, c.supp ↪ V := fun c => Function.Embedding.subtype _
  have hle : ⨆ c, (H c).map (ι c) ≤ G := by
    refine iSup_le fun c => ?_
    intro a b hab
    rw [SimpleGraph.map_adj] at hab
    obtain ⟨x, y, hxy, rfl, rfl⟩ := hab
    exact (hH c).1 hxy
  refine ⟨⨆ c, (H c).map (ι c), (isSpanner_iff_walk hle 5).2 fun u v huv => ?_, ?_⟩
  · -- An edge of `G` belongs to one component, and its spanner contains a path.
    have hu : u ∈ (G.connectedComponentMk u).supp := rfl
    have hv : v ∈ (G.connectedComponentMk u).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_congr_adj _ huv).1 hu
    obtain ⟨p, hp⟩ := (isSpanner_iff_walk (hH _).1 5).1 (hH (G.connectedComponentMk u))
      ⟨u, hu⟩ ⟨v, hv⟩ huv
    let f : H (G.connectedComponentMk u) →g ⨆ c, (H c).map (ι c) :=
      (SimpleGraph.Hom.ofLE (le_iSup (fun c => (H c).map (ι c)) (G.connectedComponentMk u))).comp
        (SimpleGraph.Embedding.map (ι (G.connectedComponentMk u)) _).toHom
    obtain ⟨q, hq⟩ : ∃ q : (⨆ c, (H c).map (ι c)).Walk (f ⟨u, hu⟩) (f ⟨v, hv⟩),
        (q.length : ℝ) ≤ 5 := ⟨p.map f, by rw [p.length_map f]; exact hp⟩
    exact ⟨q, hq⟩
  · -- The numbers of edges add up.
    have h₁ : (⨆ c, (H c).map (ι c)).edgeSet.ncard ≤
        ∑ c : G.ConnectedComponent, (2 * c.supp.ncard - 2) := by
      rw [SimpleGraph.edgeSet_iSup]
      refine (Set.ncard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [SimpleGraph.edgeSet_map]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (hcard c)
    have h₂ : ∑ c : G.ConnectedComponent, (2 * c.supp.ncard - 2) +
        2 * Fintype.card G.ConnectedComponent = 2 * Nat.card V := by
      rw [← G.sum_connectedComponent_ncard_supp, Finset.mul_sum, ← Finset.card_univ, mul_comm 2,
        ← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := (Set.ncard_pos (Set.toFinite _)).2 c.nonempty_supp
      omega
    rcases isEmpty_or_nonempty G.ConnectedComponent with hV | hV
    · simp
    · have := Fintype.card_pos (α := G.ConnectedComponent)
      omega

end Peleg1989
