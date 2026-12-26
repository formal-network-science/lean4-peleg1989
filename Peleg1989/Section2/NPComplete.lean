module

public import Peleg1989.Section2.Membership
public import Peleg1989.Section2.ReductionData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Section 2: finding a sparsest spanner is NP-complete

The reduction of `Peleg1989.Section2.Reduction` on encoded instances. `Peleg1989.spannerInstance`
computes the lists of the vertices and of the edges of `G(H)` (`Peleg1989.reductionData`), with `t = 2` and `m = K + n_x (n_x - 1) + n_y (n_y - 1)`. A graph `H` without edges, for which
`G(H)` need not be connected, is sent to a single vertex with the bound `m = K`: both instances are
positive when `K ≥ 1` and negative when `K = 0`. -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding Turing.MultiTapeTM External.GareyJohnson1979

/-! ### Isomorphic graphs -/

private theorem exists_isSpanner_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {t : ℝ} {m : ℕ} (h : ∃ G', IsSpanner G G' t ∧ G'.edgeSet.ncard ≤ m) :
    ∃ H', IsSpanner H H' t ∧ H'.edgeSet.ncard ≤ m := by
  obtain ⟨G', h, hm⟩ := h
  refine ⟨_, h.of_iso e, ?_⟩
  rwa [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)]

/-- Isomorphic graphs have `t`-spanners with the same numbers of edges. -/
theorem exists_isSpanner_iff_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (t : ℝ) (m : ℕ) :
    (∃ G', IsSpanner G G' t ∧ G'.edgeSet.ncard ≤ m) ↔
      ∃ H', IsSpanner H H' t ∧ H'.edgeSet.ncard ≤ m :=
  ⟨exists_isSpanner_of_iso e, exists_isSpanner_of_iso e.symm⟩

/-- The spanner problem on a graph `G` with the vertices `0, …, n - 1`, given by any list `E` of its
edges. -/
theorem mem_spannerProblem_iff {n : ℕ} (G : SimpleGraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, G.Adj i j ↔ i ≠ j ∧ ((i.val, j.val) ∈ E ∨ (j.val, i.val) ∈ E)) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ SpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ G', IsSpanner G G' t ∧ G'.edgeSet.ncard ≤ m := by
  let e : G ≃g graph (List.range n, E) :=
    { toEquiv := Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ => List.mem_range.symm)
      map_rel_iff' := by
        intro i j
        rw [graph_adj, hE, ne_eq, ne_eq, ← Fin.val_inj]
        rfl }
  exact and_congr_right' (and_congr_right' (exists_isSpanner_iff_of_iso e t m).symm)

/-! ### The listed graph is `G(H)` -/

section Code

variable (H : BipartiteData)

/-- The listed pairs of codes are the edges of `G(H)`. -/
private theorem mem_reductionData_edges (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    ((vertexCode u, vertexCode v) ∈ (reductionData H).2 ∨
      (vertexCode v, vertexCode u) ∈ (reductionData H).2) ↔
        s(u, v) ∈ crossSet (edgeSubtype H) ∪ triangleSet _ _ := by
  rw [reductionData, List.mem_append, List.mem_append, or_or_or_comm, mem_triangleList_iff,
    mem_crossList_iff, mem_crossList_iff]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro (⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩)
    exacts [⟨e, he, rfl⟩, ⟨e, he, Sym2.eq_swap⟩]
  · rintro ⟨e, he, h⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl ⟨e, he, rfl, rfl⟩, .inr ⟨e, he, rfl, rfl⟩]

/-- The listed graph is `G(H)`. -/
private noncomputable def reductionIso :
    reductionGraph (edgeSubtype H) ≃g graph (reductionData H) where
  toEquiv := Equiv.ofBijective
    (fun v => ⟨vertexCode v, (mem_reductionData_vertices H).2 ⟨v, rfl⟩⟩)
    ⟨fun u v h => vertexCode_injective (congrArg Subtype.val h), fun ⟨_, hn⟩ => by
      obtain ⟨v, rfl⟩ := (mem_reductionData_vertices H).1 hn
      exact ⟨v, rfl⟩⟩
  map_rel_iff' := by
    intro u v
    rw [graph_adj]
    refine Iff.trans (and_congr vertexCode_injective.ne_iff (mem_reductionData_edges H u v)) ?_
    rw [reductionGraph, SimpleGraph.fromEdgeSet_adj, and_comm]

end Code

/-! ### The reduction on encoded instances -/

/-- Whether the listed bipartite graph has an edge. -/
def hasListedEdge (H : BipartiteData) : Bool :=
  H.2.any fun e => decide (e.1 ∈ H.1.1) && decide (e.2 ∈ H.1.2)

private theorem hasListedEdge_iff (H : BipartiteData) :
    hasListedEdge H = true ↔ (edgeSubtype H).Nonempty := by
  simp only [hasListedEdge, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨e, he, h₁, h₂⟩
    exact ⟨(⟨e.1, h₁⟩, ⟨e.2, h₂⟩), he⟩
  · rintro ⟨e, he⟩
    exact ⟨_, he, e.1.2, e.2.2⟩

/-- **The reduction** from Edge Dominating Set to the 2-spanner problem: the graph `G(H)` with
`t = 2` and `m = K + n_x (n_x - 1) + n_y (n_y - 1)` when `H` has an edge, and a single vertex with
`t = 2` and `m = K` otherwise.

Departure from the paper: the paper sends every `H` to `G(H)`, which is not connected when `H` has
vertices on both sides and no edge, although it defines spanners for connected graphs only. The
instances without edges are positive when `K ≥ 1`, and so is the single vertex with `m = K`. -/
def spannerInstance (x : BipartiteData × ℕ) : GraphData × ℕ × ℕ :=
  if hasListedEdge x.1 then
    (reductionData x.1, 2, x.2 + distinctLength x.1.1.1 * (distinctLength x.1.1.1 - 1) +
      distinctLength x.1.1.2 * (distinctLength x.1.1.2 - 1))
  else (([0], []), 2, x.2)

/-- Every output of the reduction has `t = 2`, and its graph is connected. -/
theorem spannerInstance_two_and_connected (x : BipartiteData × ℕ) :
    (spannerInstance x).2.1 = 2 ∧ (graph (spannerInstance x).1).Connected := by
  by_cases h : hasListedEdge x.1
  · rw [spannerInstance, ite_eq_left h]
    exact ⟨rfl, (reductionIso x.1).connected_iff.1
      (connected_reductionGraph ((hasListedEdge_iff x.1).1 h))⟩
  · rw [spannerInstance, ite_eq_right h]
    refine ⟨rfl, ?_⟩
    have : Subsingleton {v // v ∈ ([0] : List ℕ)} := ⟨fun u v => by
      rw [Subtype.ext_iff, List.mem_singleton.1 u.2, List.mem_singleton.1 v.2]⟩
    have : Nonempty {v // v ∈ ([0] : List ℕ)} := ⟨⟨0, by simp⟩⟩
    exact ⟨fun u v => Subsingleton.elim u v ▸ .rfl⟩

/-- **Correctness of the reduction.** -/
theorem spannerInstance_mem_iff (x : BipartiteData × ℕ) :
    spannerInstance x ∈ SpannerProblem ↔ x ∈ EdgeDominatingSet := by
  obtain ⟨H, K⟩ := x
  have h₂ : EdgeDominatingSet = {x | 1 ≤ x.2 ∧ ∃ A', IsEdgeDominating (edgeSubtype x.1) A' ∧
      A'.ncard ≤ x.2} := by
    ext x
    exact and_congr_right' (exists_isEdgeDominating_edges_iff x.1 x.2)
  rw [h₂]
  unfold spannerInstance
  split_ifs with h
  · have h₁ := exists_isSpanner_reductionGraph_iff (edgeSubtype H) K
    rw [exists_isSpanner_iff_of_iso (reductionIso H), ← distinctLength_eq, ← distinctLength_eq]
      at h₁
    simp only [SpannerProblem, Set.mem_ofPred_eq, Nat.cast_ofNat, h₁]
    constructor
    · rintro ⟨-, -, A', hA', hK⟩
      -- an edge dominating set of a graph with an edge is not empty
      refine ⟨?_, A', hA', hK⟩
      obtain ⟨e, he⟩ := (hasListedEdge_iff H).1 h
      have hne : A'.Nonempty := by
        by_cases he' : e ∈ A'
        · exact ⟨e, he'⟩
        · obtain ⟨f, hf, -⟩ := hA'.2 e ⟨he, he'⟩
          exact ⟨f, hf⟩
      exact ((Set.ncard_pos A'.toFinite).2 hne).trans_le hK
    · rintro ⟨hK, hA'⟩
      exact ⟨by norm_num, by omega, hA'⟩
  · have hE : edgeSubtype H = ∅ := by
      rwa [hasListedEdge_iff, Set.not_nonempty_iff_eq_empty] at h
    simp only [SpannerProblem, Set.mem_ofPred_eq, Nat.cast_ofNat, hE]
    constructor
    · rintro ⟨-, hK, -⟩
      exact ⟨hK, ∅, ⟨le_rfl, by simp⟩, by simp⟩
    · rintro ⟨hK, -⟩
      refine ⟨by norm_num, hK, _, isSpanner_self _ (by norm_num), ?_⟩
      have : graph ([0], []) = ⊥ := by
        ext u v
        simp [graph_adj]
      simp [this]

/-! #### Polynomial time -/

private theorem computableInPolyTime_distinctLength_mul :
    ComputableInPolyTime (fun L => distinctLength L * (distinctLength L - 1)) (encList encNat)
      encNat := by
  unfold distinctLength
  fun_prop

private theorem computableInPolyTime_hasListedEdge :
    ComputableInPolyTime (fun x : BipartiteData × ℕ => hasListedEdge x.1) encBipartite encBool := by
  unfold hasListedEdge encBipartite encEdges
  fun_prop

/-- The reduction is computable in polynomial time. -/
theorem computableInPolyTime_spannerInstance :
    ComputableInPolyTime spannerInstance encBipartite encInstance := by
  have hX : ComputableInPolyTime (fun x : BipartiteData × ℕ => x.1.1.1) encBipartite
      (encList encNat) := by
    unfold encBipartite
    fun_prop
  have hY : ComputableInPolyTime (fun x : BipartiteData × ℕ => x.1.1.2) encBipartite
      (encList encNat) := by
    unfold encBipartite
    fun_prop
  have hA : ComputableInPolyTime (fun x : BipartiteData × ℕ =>
      x.1.2.map fun e => (Nat.pair 0 e.1, Nat.pair 1 e.2)) encBipartite encEdges := by
    unfold encBipartite encEdges
    fun_prop
  have hK : ComputableInPolyTime (fun x : BipartiteData × ℕ => x.2) encBipartite encNat := by
    unfold encBipartite
    fun_prop
  have hVX := (computableInPolyTime_reductionSideVertices 0).comp hX
  have hVY := (computableInPolyTime_reductionSideVertices 1).comp hY
  have hEX := (computableInPolyTime_reductionSideEdges 0).comp hX
  have hEY := (computableInPolyTime_reductionSideEdges 1).comp hY
  have hmX := computableInPolyTime_distinctLength_mul.comp hX
  have hmY := computableInPolyTime_distinctLength_mul.comp hY
  have hE := computableInPolyTime_hasListedEdge
  simp only [Function.comp_def] at hVX hVY hEX hEY hmX hmY
  unfold spannerInstance reductionData crossList triangleList encInstance encGraph
  unfold encEdges at *
  fun_prop

/-- Edge Dominating Set for bipartite graphs reduces in polynomial time to every subset of the
spanner problem that contains its instances with `t = 2` and a connected graph. -/
private theorem npComplete_of_subset {B : Set (GraphData × ℕ × ℕ)} (hB : B ∈ NP encInstance)
    (h₁ : B ⊆ SpannerProblem)
    (h₂ : ∀ x ∈ SpannerProblem, x.2.1 = 2 → (graph x.1).Connected → x ∈ B) :
    NPComplete encInstance B := by
  refine (npComplete_iff _ _).2 ⟨hB, ((npComplete_iff _ _).1 edgeDominatingSet_npComplete).2.trans
    ⟨spannerInstance, computableInPolyTime_spannerInstance, fun x => ?_⟩⟩
  rw [← spannerInstance_mem_iff]
  obtain ⟨h, h'⟩ := spannerInstance_two_and_connected x
  exact ⟨fun hx => h₂ _ hx h h', fun hx => h₁ hx⟩

/-- **Theorem 2.2** (`thm:2.2`). The problem of determining, for a given graph `G = (V, E)` and two
integers `t, m ≥ 1`, whether `G` has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem theorem2_2 : NPComplete encInstance SpannerProblem :=
  npComplete_of_subset spannerProblem_mem_NP le_rfl fun _ hx _ _ => hx

/-- **Theorem 2.2** (`thm:2.2.two`), the case that its proof reduces to: the problem is NP-complete
even for fixed `t = 2`, and for connected graphs. -/
theorem theorem2_2_two :
    NPComplete encInstance {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} :=
  npComplete_of_subset spannerProblem_two_mem_NP (Set.sep_subset _ _)
    fun _ hx ht hc => ⟨hx, ht, hc⟩

end Peleg1989
