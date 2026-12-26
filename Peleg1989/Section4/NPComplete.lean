module

public import Peleg1989.Section2.NPComplete
public import Peleg1989.Section4.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-! # Section 4: finding a sparsest spanner of a directed graph is NP-complete

The reduction of `Peleg1989.Section4.Reduction`, from Edge Dominating Set for bipartite graphs, on
encoded instances. The vertices of the directed version of `G(H)` have the codes that
`Peleg1989.reductionData` gives to the vertices of `G(H)`, and `directedInstance` computes the lists
of the vertices and of the arcs, with `t = 2` and `m = K + 3 (n_x choose 2) + 3 (n_y choose 2)`. An
instance with `K = 0`, which is negative, is sent to one with `m = 0`, which is negative too. -/

@[expose] public section

namespace Peleg1989

open External.GareyJohnson1979
open Cslib Cslib.Encoding Turing.MultiTapeTM

/-! ### Isomorphic directed graphs -/

private theorem hasWalk_equiv {V W : Type*} {D : Digraph V} {E : Digraph W} (e : V ≃ W)
    (he : ∀ u v, D.Adj u v ↔ E.Adj (e u) (e v)) {n : ℕ} {u v : V} :
    HasWalk D n u v ↔ HasWalk E n (e u) (e v) := by
  induction n generalizing u with
  | zero => exact e.injective.eq_iff.symm
  | succ n ih =>
    simp only [HasWalk, he, ih]
    exact (e.surjective.exists (p := fun w => E.Adj (e u) w ∧ HasWalk E n w (e v))).symm

private theorem exists_isDirectedSpanner_of_equiv {V W : Type*} {D : Digraph V} {E : Digraph W}
    (e : V ≃ W) (he : ∀ u v, D.Adj u v ↔ E.Adj (e u) (e v)) {t : ℝ} {m : ℕ}
    (h : ∃ D', IsDirectedSpanner D D' t ∧ (arcs D').ncard ≤ m) :
    ∃ E', IsDirectedSpanner E E' t ∧ (arcs E').ncard ≤ m := by
  obtain ⟨D', ⟨hle, hD⟩, hm⟩ := h
  let E' : Digraph W := ⟨fun u v => D'.Adj (e.symm u) (e.symm v)⟩
  have he' : ∀ u v, D'.Adj u v ↔ E'.Adj (e u) (e v) := by simp [E']
  refine ⟨E', ⟨fun u v huv => ?_, fun u v huv => ?_⟩, ?_⟩
  · simpa using (he _ _).1 (hle huv)
  · obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    have := hD u v
    simp only [Reaches, ddist, hasWalk_equiv e he, hasWalk_equiv e he'] at this
    exact this huv
  · have hi : Function.Injective (Prod.map e e) := e.injective.prodMap e.injective
    have : arcs E' = Prod.map e e '' arcs D' := by
      ext ⟨u, v⟩
      obtain ⟨u, rfl⟩ := e.surjective u
      obtain ⟨v, rfl⟩ := e.surjective v
      exact (he' u v).symm.trans (hi.mem_set_image (s := arcs D') (a := (u, v))).symm
    rwa [this, Set.ncard_image_of_injective _ hi]

/-- Isomorphic directed graphs have `t`-spanners with the same numbers of arcs. -/
theorem exists_isDirectedSpanner_iff_of_equiv {V W : Type*} {D : Digraph V} {E : Digraph W}
    (e : V ≃ W) (he : ∀ u v, D.Adj u v ↔ E.Adj (e u) (e v)) (t : ℝ) (m : ℕ) :
    (∃ D', IsDirectedSpanner D D' t ∧ (arcs D').ncard ≤ m) ↔
      ∃ E', IsDirectedSpanner E E' t ∧ (arcs E').ncard ≤ m :=
  ⟨exists_isDirectedSpanner_of_equiv e he,
    exists_isDirectedSpanner_of_equiv e.symm fun u v => by simp [he]⟩

/-- The spanner problem on a directed graph `D` with the vertices `0, …, n - 1` and without loops,
given by any list `E` of its arcs. -/
theorem mem_directedSpannerProblem_iff {n : ℕ} (D : Digraph (Fin n)) {E : List (ℕ × ℕ)}
    (hE : ∀ i j : Fin n, D.Adj i j ↔ i ≠ j ∧ (i.val, j.val) ∈ E) (t m : ℕ) :
    ((List.range n, E), t, m) ∈ DirectedSpannerProblem ↔
      1 ≤ t ∧ 1 ≤ m ∧ ∃ D', IsDirectedSpanner D D' t ∧ (arcs D').ncard ≤ m := by
  let e : Fin n ≃ {v // v ∈ List.range n} :=
    Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ => List.mem_range.symm)
  refine and_congr_right' (and_congr_right' (exists_isDirectedSpanner_iff_of_equiv
    (E := digraph (List.range n, E)) e (fun i j => ?_) t m).symm)
  exact (hE i j).trans (and_congr_left' e.injective.ne_iff.symm)

/-! ### The directed version of `G(H)` as a list of vertices and a list of arcs -/

/-- The codes of the edges `E_{xy}` of `G(H)`, each in one direction. -/
def triangleList (H : BipartiteData) : List (ℕ × ℕ) :=
  reductionSideEdges 0 H.1.1 ++ reductionSideEdges 1 H.1.2

/-- The directed version of `G(H)`, by the lists of the codes of its vertices and of its arcs: the
vertices of `G(H)`, the edges of `H` from `X` to `Y`, and both directions of the edges `E_{xy}`. -/
def directedReductionData (H : BipartiteData) : GraphData :=
  ((reductionData H).1, H.2.map (fun e => (Nat.pair 0 e.1, Nat.pair 1 e.2)) ++
    (triangleList H ++ (triangleList H).map fun e => (e.2, e.1)))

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

variable (H : BipartiteData)

/-- The edges of `H` as pairs of listed vertices. -/
private def listedEdges : Set ({v // v ∈ H.1.1} × {v // v ∈ H.1.2}) :=
  {e | (e.1.val, e.2.val) ∈ H.2}

private theorem mem_vertices_iff {n : ℕ} : n ∈ (directedReductionData H).1 ↔
    ∃ v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}, vertexCode v = n := by
  simp only [directedReductionData, reductionData, reductionSideVertices, List.mem_append,
    List.mem_map, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩))
    exacts [⟨.x ⟨i, hi⟩, rfl⟩, ⟨.xx ⟨i, hi⟩ ⟨j, hj⟩ h, rfl⟩, ⟨.y ⟨i, hi⟩, rfl⟩,
      ⟨.yy ⟨i, hi⟩ ⟨j, hj⟩ h, rfl⟩]
  · rintro ⟨i | i | ⟨i, j, h⟩ | ⟨i, j, h⟩, rfl⟩
    exacts [.inl (.inl ⟨i, i.2, rfl⟩), .inr (.inl ⟨i, i.2, rfl⟩),
      .inl (.inr ⟨i, i.2, j, j.2, h, rfl⟩), .inr (.inr ⟨i, i.2, j, j.2, h, rfl⟩)]

private theorem mem_reductionSideEdges {c : ℕ} {e : ℕ × ℕ} : e ∈ reductionSideEdges c L ↔
    ∃ i ∈ L, ∃ j ∈ L, i < j ∧ (e = (Nat.pair c i, Nat.pair c j) ∨
      e = (Nat.pair c i, Nat.pair (c + 2) (Nat.pair i j)) ∨
        e = (Nat.pair c j, Nat.pair (c + 2) (Nat.pair i j))) := by
  simp only [reductionSideEdges, List.mem_flatMap, List.mem_filter, decide_eq_true_eq, and_assoc,
    List.mem_cons, List.not_mem_nil, or_false]

/-- The listed pairs of codes are the edges `E_{xy}`, each in one direction. -/
private theorem mem_triangleList_iff (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    ((vertexCode u, vertexCode v) ∈ triangleList H ∨
      (vertexCode v, vertexCode u) ∈ triangleList H) ↔ s(u, v) ∈ triangleSet _ _ := by
  have hl : ∀ e, e ∈ triangleList H ↔
      e ∈ reductionSideEdges 0 H.1.1 ∨ e ∈ reductionSideEdges 1 H.1.2 := fun e => List.mem_append
  constructor
  · have key : ∀ u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2},
        (vertexCode u, vertexCode v) ∈ triangleList H → s(u, v) ∈ triangleSet _ _ := by
      intro u v h
      have heq (u' v' : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2})
          (h : (vertexCode u, vertexCode v) = (vertexCode u', vertexCode v')) :
          s(u, v) = s(u', v') := by
        rw [vertexCode_injective (Prod.mk.inj h).1, vertexCode_injective (Prod.mk.inj h).2]
      rw [hl, mem_reductionSideEdges, mem_reductionSideEdges] at h
      rcases h with ⟨i, hi, j, hj, hij, h⟩ | ⟨i, hi, j, hj, hij, h⟩
      · let p : {v // v ∈ H.1.1} := ⟨i, hi⟩
        let q : {v // v ∈ H.1.1} := ⟨j, hj⟩
        have hpq : p < q := hij
        rcases h with h | h | h
        · exact .inl (.inl ⟨p, q, hpq, .inl (heq (.x p) (.x q) h)⟩)
        · exact .inl (.inl ⟨p, q, hpq, .inr (heq (.x p) (.xx p q hpq) h)⟩)
        · exact .inr (.inl ⟨p, q, hpq, heq (.x q) (.xx p q hpq) h⟩)
      · let p : {v // v ∈ H.1.2} := ⟨i, hi⟩
        let q : {v // v ∈ H.1.2} := ⟨j, hj⟩
        have hpq : p < q := hij
        rcases h with h | h | h
        · exact .inl (.inr ⟨p, q, hpq, .inl (heq (.y p) (.y q) h)⟩)
        · exact .inl (.inr ⟨p, q, hpq, .inr (heq (.y p) (.yy p q hpq) h)⟩)
        · exact .inr (.inr ⟨p, q, hpq, heq (.y q) (.yy p q hpq) h⟩)
    rintro (h | h)
    · exact key u v h
    · rw [Sym2.eq_swap]
      exact key v u h
  · have key : ∀ e ∈ triangleSet {v // v ∈ H.1.1} {v // v ∈ H.1.2}, ∃ u v, e = s(u, v) ∧
        (vertexCode u, vertexCode v) ∈ triangleList H := by
      rintro _ ((⟨i, j, h, rfl | rfl⟩ | ⟨i, j, h, rfl | rfl⟩) |
        (⟨i, j, h, rfl⟩ | ⟨i, j, h, rfl⟩)) <;>
        refine ⟨_, _, rfl, ?_⟩ <;> rw [hl, mem_reductionSideEdges, mem_reductionSideEdges]
      · exact .inl ⟨i, i.2, j, j.2, h, .inl rfl⟩
      · exact .inl ⟨i, i.2, j, j.2, h, .inr (.inl rfl)⟩
      · exact .inr ⟨i, i.2, j, j.2, h, .inl rfl⟩
      · exact .inr ⟨i, i.2, j, j.2, h, .inr (.inl rfl)⟩
      · exact .inl ⟨i, i.2, j, j.2, h, .inr (.inr rfl)⟩
      · exact .inr ⟨i, i.2, j, j.2, h, .inr (.inr rfl)⟩
    intro h
    obtain ⟨u', v', e, h'⟩ := key _ h
    rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [.inl h', .inr h']

/-- The listed pairs of codes are the arcs of the directed version of `G(H)`. -/
private theorem mem_arcs_iff (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    (vertexCode u, vertexCode v) ∈ (directedReductionData H).2 ↔
      (directedReductionGraph (listedEdges H)).Adj u v := by
  rw [directedReductionGraph_adj_iff, ← mem_triangleList_iff, directedReductionData,
    List.mem_append, List.mem_append, List.mem_map, List.mem_map]
  refine or_congr ⟨?_, ?_⟩ (or_congr_right ⟨?_, fun h => ⟨_, h, rfl⟩⟩)
  · rintro ⟨⟨i, a⟩, hf, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rcases u with u | u | ⟨u, u', hu⟩ | ⟨u, u', hu⟩ <;>
      simp only [vertexCode, Nat.pair_eq_pair] at h₁ <;> try omega
    rcases v with v | v | ⟨v, v', hv⟩ | ⟨v, v', hv⟩ <;>
      simp only [vertexCode, Nat.pair_eq_pair] at h₂ <;> try omega
    refine ⟨(u, v), ?_, rfl, rfl⟩
    simpa [listedEdges, ← h₁.2, ← h₂.2] using hf
  · rintro ⟨e, he, rfl, rfl⟩
    exact ⟨_, he, rfl⟩
  · rintro ⟨⟨a, b⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    exact h

/-- The listed directed graph is the directed version of `G(H)`. -/
private theorem exists_isDirectedSpanner_directedReductionData_iff (m : ℕ) :
    (∃ D', IsDirectedSpanner (digraph (directedReductionData H)) D' 2 ∧ (arcs D').ncard ≤ m) ↔
      ∃ D', IsDirectedSpanner (directedReductionGraph (listedEdges H)) D' 2 ∧
        (arcs D').ncard ≤ m := by
  let e : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2} ≃ {v // v ∈ (directedReductionData H).1} :=
    Equiv.ofBijective (fun v => ⟨vertexCode v, (mem_vertices_iff H).2 ⟨v, rfl⟩⟩)
      ⟨fun u v h => vertexCode_injective (congrArg Subtype.val h), fun ⟨_, hn⟩ => by
        obtain ⟨v, rfl⟩ := (mem_vertices_iff H).1 hn
        exact ⟨v, rfl⟩⟩
  refine (exists_isDirectedSpanner_iff_of_equiv e (fun u v => ?_) 2 m).symm
  refine (mem_arcs_iff H u v).symm.trans (and_iff_right_of_imp fun h => ?_).symm
  rw [e.injective.ne_iff]
  rintro rfl
  have h' := (mem_arcs_iff H u u).1 h
  cases u <;> first
    | exact h' rfl
    | exact h'

end Code

/-! ### The reduction on encoded instances -/

/-- **The reduction for directed graphs** on encoded instances: the directed version of `G(H)` with
`t = 2` and `m = K + 3 (n_x choose 2) + 3 (n_y choose 2)`, or `m = 0` for `K = 0`. -/
def directedInstance (x : BipartiteData × ℕ) : GraphData × ℕ × ℕ :=
  (directedReductionData x.1, 2, if x.2 = 0 then 0 else
    x.2 + 3 * (distinctLength x.1.1.1).choose 2 + 3 * (distinctLength x.1.1.2).choose 2)

private theorem distinctLength_eq_natCard (L : List ℕ) :
    distinctLength L = Nat.card {v // v ∈ L} := by
  rw [distinctLength, Cslib.Complexity.Graph.length_distinctVertices,
    ← Cslib.Complexity.Graph.natCard_vertexSubtype]

/-- The edge dominating sets of the listed edges are those of the pairs of listed vertices. -/
private theorem exists_isEdgeDominating_edges_iff (H : BipartiteData) (K : ℕ) :
    (∃ A', IsEdgeDominating (edges H) A' ∧ A'.ncard ≤ K) ↔
      ∃ A', IsEdgeDominating (listedEdges H) A' ∧ A'.ncard ≤ K := by
  let f : {i // i ∈ H.1.1} × {i // i ∈ H.1.2} → ℕ × ℕ := Prod.map Subtype.val Subtype.val
  have hf : Function.Injective f := Subtype.val_injective.prodMap Subtype.val_injective
  constructor
  · rintro ⟨A', ⟨hA, hdom⟩, hK⟩
    refine ⟨f ⁻¹' A', ⟨fun e he => (hA he).1, fun e he => ?_⟩, ?_⟩
    · obtain ⟨a, ha, hae⟩ := hdom (f e) ⟨⟨he.1, e.1.2, e.2.2⟩, he.2⟩
      exact ⟨(⟨a.1, (hA ha).2.1⟩, ⟨a.2, (hA ha).2.2⟩), ha,
        hae.imp (fun h => Subtype.ext h) fun h => Subtype.ext h⟩
    · rwa [Set.ncard_preimage_of_injective_subset_range hf]
      exact fun a ha => ⟨(⟨a.1, (hA ha).2.1⟩, ⟨a.2, (hA ha).2.2⟩), rfl⟩
  · rintro ⟨A', ⟨hA, hdom⟩, hK⟩
    refine ⟨f '' A', ⟨?_, ?_⟩, by rwa [Set.ncard_image_of_injective _ hf]⟩
    · rintro _ ⟨e, he, rfl⟩
      exact ⟨hA he, e.1.2, e.2.2⟩
    · rintro ⟨x, y⟩ ⟨⟨h, hx, hy⟩, hne⟩
      obtain ⟨a, ha, hae⟩ := hdom (⟨x, hx⟩, ⟨y, hy⟩) ⟨h, fun h' => hne ⟨_, h', rfl⟩⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, hae.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

/-- **Correctness of the reduction.** -/
theorem directedInstance_mem_iff (x : BipartiteData × ℕ) :
    directedInstance x ∈ DirectedSpannerProblem ↔ x ∈ EdgeDominatingSet := by
  obtain ⟨H, K⟩ := x
  simp only [directedInstance, DirectedSpannerProblem, EdgeDominatingSet, Set.mem_ofPred_eq,
    Nat.cast_ofNat]
  rw [exists_isDirectedSpanner_directedReductionData_iff, exists_isEdgeDominating_edges_iff,
    ← exists_isDirectedSpanner_two_iff, distinctLength_eq_natCard, distinctLength_eq_natCard]
  by_cases hK : K = 0
  · simp [hK]
  · rw [ite_eq_right hK]
    have h1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 hK
    exact ⟨fun h => ⟨h1, h.2.2⟩, fun h => ⟨one_le_two, by omega, h.2⟩⟩

/-! #### Polynomial time -/

private theorem computableInPolyTime_triangleList :
    ComputableInPolyTime (fun x : BipartiteData × ℕ => triangleList x.1) encBipartite encEdges := by
  unfold triangleList reductionSideEdges encBipartite encEdges
  fun_prop

private theorem computableInPolyTime_choose_distinctLength :
    ComputableInPolyTime (fun L => (distinctLength L).choose 2) (encList encNat) encNat := by
  unfold distinctLength
  exact .binary_choose' (by fun_prop) (.const 2)

/-- The reduction is computable in polynomial time. -/
theorem computableInPolyTime_directedInstance :
    ComputableInPolyTime directedInstance encBipartite encInstance := by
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
  have hV : ComputableInPolyTime (fun x : BipartiteData × ℕ => (reductionData x.1).1) encBipartite
      (encList encNat) := by
    unfold reductionData reductionSideVertices
    fun_prop
  have hE := computableInPolyTime_triangleList
  have hmX := computableInPolyTime_choose_distinctLength.comp hX
  have hmY := computableInPolyTime_choose_distinctLength.comp hY
  simp only [Function.comp_def] at hmX hmY
  unfold directedInstance directedReductionData encInstance encGraph
  unfold encEdges at *
  fun_prop

/-! ### NP-completeness -/

/-- **Section 4, NP-completeness** (`text:4-np`). The NP-completeness result is extended to directed
graphs: the problem of determining, for a given directed graph and two integers `t, m ≥ 1`, whether
it has a `t`-spanner with `m` or fewer edges, is NP-complete. -/
theorem directed_npComplete : NPComplete encInstance DirectedSpannerProblem :=
  (npComplete_iff _ _).2 ⟨directedSpannerProblem_mem_NP,
    ((npComplete_iff _ _).1 edgeDominatingSet_npComplete).2.trans ⟨directedInstance,
      computableInPolyTime_directedInstance, fun x => (directedInstance_mem_iff x).symm⟩⟩

/-- The directed problem is NP-complete for fixed `t = 2`. -/
theorem directed_npComplete_two :
    NPComplete encInstance {x ∈ DirectedSpannerProblem | x.2.1 = 2} :=
  (npComplete_iff _ _).2 ⟨directedSpannerProblem_two_mem_NP,
    ((npComplete_iff _ _).1 edgeDominatingSet_npComplete).2.trans ⟨directedInstance,
      computableInPolyTime_directedInstance, fun x =>
        (directedInstance_mem_iff x).symm.trans (and_iff_left rfl).symm⟩⟩

end Peleg1989
