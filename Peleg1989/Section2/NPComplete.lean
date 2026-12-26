module

public import Peleg1989.Section2.Membership
public import Peleg1989.Section2.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Section 2: finding a sparsest spanner is NP-complete

The reduction of `Peleg1989.Section2.Reduction` on encoded instances. An instance of Edge Dominating
Set lists the vertices of `X` and of `Y` and the edges of `H`, possibly with repetitions and with
pairs that are not in `X × Y`. The vertices of `G(H)` are numbered by an injective code
(`vertexCode`), and `spannerInstance` computes the lists of the vertices and of the edges of `G(H)`,
with `t = 2` and `m = K + n_x (n_x - 1) + n_y (n_y - 1)`. A graph `H` without edges, for which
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

/-! ### The graph `G(H)` as a list of vertices and a list of edges -/

section Code

variable {L M : List ℕ}

/-- The code of the vertices of `G(H)`, for the vertices of `X` listed in `L` and those of `Y` in
`M`: a pair of a number for the kind of the vertex and a number for its indices. -/
private def vertexCode : Vertex {v // v ∈ L} {v // v ∈ M} → ℕ
  | .x i => Nat.pair 0 i
  | .y a => Nat.pair 1 a
  | .xx i j _ => Nat.pair 2 (Nat.pair i j)
  | .yy a b _ => Nat.pair 3 (Nat.pair a b)

private theorem vertexCode_injective :
    Function.Injective (vertexCode : Vertex {v // v ∈ L} {v // v ∈ M} → ℕ) := by
  rintro (i | i | ⟨i, j, h⟩ | ⟨i, j, h⟩) (k | k | ⟨k, l, h'⟩ | ⟨k, l, h'⟩) e <;>
    simp only [vertexCode, Nat.pair_eq_pair, Subtype.val_inj, OfNat.zero_ne_ofNat,
      OfNat.ofNat_ne_zero, zero_ne_one, one_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one,
      Nat.reduceEqDiff, false_and, true_and] at e
  · rw [e]
  · rw [e]
  · obtain ⟨rfl, rfl⟩ := e
    rfl
  · obtain ⟨rfl, rfl⟩ := e
    rfl

private theorem sym2_eq_of_code {u v : Vertex {v // v ∈ L} {v // v ∈ M}}
    (u' v' : Vertex {v // v ∈ L} {v // v ∈ M})
    (h : (vertexCode u, vertexCode v) = (vertexCode u', vertexCode v')) : s(u, v) = s(u', v') := by
  rw [vertexCode_injective (Prod.mk.inj h).1, vertexCode_injective (Prod.mk.inj h).2]

/-- The codes of the vertices of `G(H)` that come from one side of `H`, the vertices of the side of
the kind `c` and the vertices for its pairs of the kind `c + 2`. -/
def reductionSideVertices (c : ℕ) (L : List ℕ) : List ℕ :=
  L.map (Nat.pair c) ++ L.flatMap fun i =>
    (L.filter fun j => decide (i < j)).map fun j => Nat.pair (c + 2) (Nat.pair i j)

/-- The codes of the edges of `E_{xy}` that come from one side of `H`: the edges `(x_i, x_j)`,
`(x_i, x_{ij})` and `(x_j, x_{ij})` for `i < j`. -/
def reductionSideEdges (c : ℕ) (L : List ℕ) : List (ℕ × ℕ) :=
  L.flatMap fun i => (L.filter fun j => decide (i < j)).flatMap fun j =>
    [(Nat.pair c i, Nat.pair c j), (Nat.pair c i, Nat.pair (c + 2) (Nat.pair i j)),
      (Nat.pair c j, Nat.pair (c + 2) (Nat.pair i j))]

/-- The graph `G(H)`, by the lists of the codes of its vertices and of its edges. -/
def reductionData (H : BipartiteData) : GraphData :=
  (reductionSideVertices 0 H.1.1 ++ reductionSideVertices 1 H.1.2,
    H.2.map (fun e => (Nat.pair 0 e.1, Nat.pair 1 e.2)) ++
      (reductionSideEdges 0 H.1.1 ++ reductionSideEdges 1 H.1.2))

private theorem mem_reductionSideVertices {c n : ℕ} : n ∈ reductionSideVertices c L ↔
    (∃ i ∈ L, Nat.pair c i = n) ∨
      ∃ i ∈ L, ∃ j ∈ L, i < j ∧ Nat.pair (c + 2) (Nat.pair i j) = n := by
  simp only [reductionSideVertices, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_filter, decide_eq_true_eq, and_assoc]

private theorem mem_reductionSideEdges {c : ℕ} {e : ℕ × ℕ} : e ∈ reductionSideEdges c L ↔
    ∃ i ∈ L, ∃ j ∈ L, i < j ∧ (e = (Nat.pair c i, Nat.pair c j) ∨
      e = (Nat.pair c i, Nat.pair (c + 2) (Nat.pair i j)) ∨
        e = (Nat.pair c j, Nat.pair (c + 2) (Nat.pair i j))) := by
  simp only [reductionSideEdges, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc,
    List.mem_cons, List.not_mem_nil, or_false]

variable (H : BipartiteData)

/-- The edges of `H` as pairs of listed vertices. -/
private def edgeSubtype : Set ({v // v ∈ H.1.1} × {v // v ∈ H.1.2}) :=
  {e | (e.1.val, e.2.val) ∈ H.2}

private theorem mem_reductionData_vertices {n : ℕ} :
    n ∈ (reductionData H).1 ↔ ∃ v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}, vertexCode v = n := by
  rw [reductionData, List.mem_append, mem_reductionSideVertices, mem_reductionSideVertices]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩))
    exacts [⟨.x ⟨i, hi⟩, rfl⟩, ⟨.xx ⟨i, hi⟩ ⟨j, hj⟩ h, rfl⟩, ⟨.y ⟨i, hi⟩, rfl⟩,
      ⟨.yy ⟨i, hi⟩ ⟨j, hj⟩ h, rfl⟩]
  · rintro ⟨i | i | ⟨i, j, h⟩ | ⟨i, j, h⟩, rfl⟩
    exacts [.inl (.inl ⟨i, i.2, rfl⟩), .inr (.inl ⟨i, i.2, rfl⟩),
      .inl (.inr ⟨i, i.2, j, j.2, h, rfl⟩), .inr (.inr ⟨i, i.2, j, j.2, h, rfl⟩)]

/-- The listed pairs of codes are the edges of `G(H)`. -/
private theorem mem_reductionData_edges (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    ((vertexCode u, vertexCode v) ∈ (reductionData H).2 ∨
      (vertexCode v, vertexCode u) ∈ (reductionData H).2) ↔
        s(u, v) ∈ crossSet (edgeSubtype H) ∪ triangleSet _ _ := by
  have hl : ∀ e, e ∈ (reductionData H).2 ↔ (∃ f ∈ H.2, (Nat.pair 0 f.1, Nat.pair 1 f.2) = e) ∨
      e ∈ reductionSideEdges 0 H.1.1 ∨ e ∈ reductionSideEdges 1 H.1.2 := fun e => by
    simp only [reductionData, List.mem_append, List.mem_map]
  constructor
  · have key : ∀ u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2},
        (vertexCode u, vertexCode v) ∈ (reductionData H).2 →
          s(u, v) ∈ crossSet (edgeSubtype H) ∪ triangleSet _ _ := by
      intro u v h
      rw [hl, mem_reductionSideEdges, mem_reductionSideEdges] at h
      rcases h with ⟨⟨i, a⟩, hf, h⟩ | ⟨i, hi, j, hj, hij, h⟩ | ⟨i, hi, j, hj, hij, h⟩
      · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
        rcases u with u | u | ⟨u, u', hu⟩ | ⟨u, u', hu⟩ <;>
          simp only [vertexCode, Nat.pair_eq_pair] at h₁ <;> try omega
        rcases v with v | v | ⟨v, v', hv⟩ | ⟨v, v', hv⟩ <;>
          simp only [vertexCode, Nat.pair_eq_pair] at h₂ <;> try omega
        refine .inl ⟨(u, v), ?_, rfl⟩
        simpa [edgeSubtype, ← h₁.2, ← h₂.2] using hf
      · let p : {v // v ∈ H.1.1} := ⟨i, hi⟩
        let q : {v // v ∈ H.1.1} := ⟨j, hj⟩
        have hpq : p < q := hij
        rcases h with h | h | h
        · exact .inr (.inl (.inl ⟨p, q, hpq, .inl (sym2_eq_of_code (.x p) (.x q) h)⟩))
        · exact .inr (.inl (.inl ⟨p, q, hpq, .inr (sym2_eq_of_code (.x p) (.xx p q hpq) h)⟩))
        · exact .inr (.inr (.inl ⟨p, q, hpq, sym2_eq_of_code (.x q) (.xx p q hpq) h⟩))
      · let p : {v // v ∈ H.1.2} := ⟨i, hi⟩
        let q : {v // v ∈ H.1.2} := ⟨j, hj⟩
        have hpq : p < q := hij
        rcases h with h | h | h
        · exact .inr (.inl (.inr ⟨p, q, hpq, .inl (sym2_eq_of_code (.y p) (.y q) h)⟩))
        · exact .inr (.inl (.inr ⟨p, q, hpq, .inr (sym2_eq_of_code (.y p) (.yy p q hpq) h)⟩))
        · exact .inr (.inr (.inr ⟨p, q, hpq, sym2_eq_of_code (.y q) (.yy p q hpq) h⟩))
    rintro (h | h)
    · exact key u v h
    · rw [Sym2.eq_swap]
      exact key v u h
  · have key : ∀ e ∈ crossSet (edgeSubtype H) ∪ triangleSet _ _, ∃ u v, e = s(u, v) ∧
        (vertexCode u, vertexCode v) ∈ (reductionData H).2 := by
      rintro _ (⟨e, he, rfl⟩ | (⟨i, j, h, rfl | rfl⟩ | ⟨i, j, h, rfl | rfl⟩) |
        (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)) <;>
        refine ⟨_, _, rfl, ?_⟩ <;> rw [hl, mem_reductionSideEdges, mem_reductionSideEdges]
      · exact .inl ⟨_, he, rfl⟩
      · exact .inr (.inl ⟨i, i.2, j, j.2, h, .inl rfl⟩)
      · exact .inr (.inl ⟨i, i.2, j, j.2, h, .inr (.inl rfl)⟩)
      · exact .inr (.inr ⟨i, i.2, j, j.2, h, .inl rfl⟩)
      · exact .inr (.inr ⟨i, i.2, j, j.2, h, .inr (.inl rfl)⟩)
      · exact .inr (.inl ⟨i, i.2, j, j.2, h, .inr (.inr rfl)⟩)
      · exact .inr (.inr ⟨i, i.2, j, j.2, h, .inr (.inr rfl)⟩)
    intro h
    obtain ⟨u', v', e, h'⟩ := key _ h
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl h', .inr h']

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

/-- The number of the distinct elements of a list. -/
def distinctLength (L : List ℕ) : ℕ :=
  (⟨L, []⟩ : Cslib.Complexity.Graph).distinctVertices.length

private theorem distinctLength_eq (L : List ℕ) : distinctLength L = Nat.card {v // v ∈ L} := by
  rw [distinctLength, Cslib.Complexity.Graph.length_distinctVertices,
    ← Cslib.Complexity.Graph.natCard_vertexSubtype]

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

/-- The edge dominating sets of the listed edges are those of the pairs of listed vertices. -/
private theorem exists_isEdgeDominating_edges_iff (H : BipartiteData) (K : ℕ) :
    (∃ A', IsEdgeDominating (edges H) A' ∧ A'.ncard ≤ K) ↔
      ∃ A', IsEdgeDominating (edgeSubtype H) A' ∧ A'.ncard ≤ K := by
  let φ : {v // v ∈ H.1.1} × {v // v ∈ H.1.2} → ℕ × ℕ := Prod.map Subtype.val Subtype.val
  have hφ : Function.Injective φ := Subtype.val_injective.prodMap Subtype.val_injective
  have hA : edges H = φ '' edgeSubtype H := by
    ext e
    constructor
    · rintro ⟨he, h₁, h₂⟩
      exact ⟨(⟨e.1, h₁⟩, ⟨e.2, h₂⟩), he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      exact ⟨he, e.1.2, e.2.2⟩
  have key : ∀ A', IsEdgeDominating (φ '' edgeSubtype H) (φ '' A') ↔
      IsEdgeDominating (edgeSubtype H) A' := by
    intro A'
    simp only [IsEdgeDominating, Set.image_subset_image_iff hφ, ← Set.image_sdiff hφ,
      Set.forall_mem_image, Set.exists_mem_image]
    simp only [φ, Prod.map_fst, Prod.map_snd, Subtype.val_inj]
  rw [hA]
  constructor
  · rintro ⟨A', h, hK⟩
    obtain ⟨A', rfl⟩ := Set.subset_range_iff_exists_image_eq.1
      (h.1.trans (Set.image_subset_range _ _))
    exact ⟨A', (key A').1 h, by rwa [Set.ncard_image_of_injective _ hφ] at hK⟩
  · rintro ⟨A', h, hK⟩
    exact ⟨φ '' A', (key A').2 h, by rwa [Set.ncard_image_of_injective _ hφ]⟩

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

private theorem computableInPolyTime_reductionSideVertices (c : ℕ) :
    ComputableInPolyTime (reductionSideVertices c) (encList encNat) (encList encNat) := by
  unfold reductionSideVertices
  fun_prop

private theorem computableInPolyTime_reductionSideEdges (c : ℕ) :
    ComputableInPolyTime (reductionSideEdges c) (encList encNat) encEdges := by
  unfold reductionSideEdges encEdges
  fun_prop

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
  unfold spannerInstance reductionData encInstance encGraph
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

/-- **Theorem 2.2** (`thm:2.2.two`), the case that its proof reduces to: the problem is NP-complete even
for fixed `t = 2`, and for connected graphs. -/
theorem theorem2_2_two :
    NPComplete encInstance {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} :=
  npComplete_of_subset spannerProblem_two_mem_NP (Set.sep_subset _ _)
    fun _ hx ht hc => ⟨hx, ht, hc⟩

end Peleg1989
