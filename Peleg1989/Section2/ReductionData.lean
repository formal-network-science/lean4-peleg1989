module

public import Peleg1989.Basic.PolyTime
public import Peleg1989.Section2.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! # Section 2: the graph `G(H)` on encoded instances

An instance of Edge Dominating Set lists the vertices of `X` and of `Y` and the edges of `H`,
possibly with repetitions and with pairs that are not in `X × Y`. The vertices of `G(H)` are
numbered by an injective code (`Peleg1989.vertexCode`), and `Peleg1989.reductionData` is the list of
its vertices and the list of its edges: those of `H` (`Peleg1989.crossList`) and those of the
triangles (`Peleg1989.triangleList`). The reductions of Theorem 2.2 and of Section 4 use these
lists. -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding Turing.MultiTapeTM External.GareyJohnson1979

/-! ### The graph `G(H)` as a list of vertices and a list of edges -/

section Code

variable {L M : List ℕ}

/-- The code of the vertices of `G(H)`, for the vertices of `X` listed in `L` and those of `Y` in
`M`: a pair of a number for the kind of the vertex and a number for its indices. -/
def vertexCode : Vertex {v // v ∈ L} {v // v ∈ M} → ℕ
  | .x i => Nat.pair 0 i
  | .y a => Nat.pair 1 a
  | .xx i j _ => Nat.pair 2 (Nat.pair i j)
  | .yy a b _ => Nat.pair 3 (Nat.pair a b)

/-- The code of the vertices is injective. -/
theorem vertexCode_injective :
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

/-- The codes of the edges of `H`, each from `X` to `Y`. -/
def crossList (H : BipartiteData) : List (ℕ × ℕ) :=
  H.2.map fun e => (Nat.pair 0 e.1, Nat.pair 1 e.2)

/-- The codes of the edges `E_{xy}` of `G(H)`, each in one direction. -/
def triangleList (H : BipartiteData) : List (ℕ × ℕ) :=
  reductionSideEdges 0 H.1.1 ++ reductionSideEdges 1 H.1.2

/-- The graph `G(H)`, by the lists of the codes of its vertices and of its edges. -/
def reductionData (H : BipartiteData) : GraphData :=
  (reductionSideVertices 0 H.1.1 ++ reductionSideVertices 1 H.1.2, crossList H ++ triangleList H)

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
def edgeSubtype : Set ({v // v ∈ H.1.1} × {v // v ∈ H.1.2}) :=
  {e | (e.1.val, e.2.val) ∈ H.2}

/-- The listed numbers are the codes of the vertices of `G(H)`. -/
theorem mem_reductionData_vertices {n : ℕ} :
    n ∈ (reductionData H).1 ↔ ∃ v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}, vertexCode v = n := by
  rw [reductionData, List.mem_append, mem_reductionSideVertices, mem_reductionSideVertices]
  constructor
  · rintro ((⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩) | (⟨i, hi, rfl⟩ | ⟨i, hi, j, hj, h, rfl⟩))
    exacts [⟨.x ⟨i, hi⟩, rfl⟩, ⟨.xx ⟨i, hi⟩ ⟨j, hj⟩ h, rfl⟩, ⟨.y ⟨i, hi⟩, rfl⟩,
      ⟨.yy ⟨i, hi⟩ ⟨j, hj⟩ h, rfl⟩]
  · rintro ⟨i | i | ⟨i, j, h⟩ | ⟨i, j, h⟩, rfl⟩
    exacts [.inl (.inl ⟨i, i.2, rfl⟩), .inr (.inl ⟨i, i.2, rfl⟩),
      .inl (.inr ⟨i, i.2, j, j.2, h, rfl⟩), .inr (.inr ⟨i, i.2, j, j.2, h, rfl⟩)]

/-- The listed pairs of codes are the edges `E_{xy}`, each in one direction. -/
theorem mem_triangleList_iff (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    ((vertexCode u, vertexCode v) ∈ triangleList H ∨
      (vertexCode v, vertexCode u) ∈ triangleList H) ↔ s(u, v) ∈ triangleSet _ _ := by
  have hl : ∀ e, e ∈ triangleList H ↔
      e ∈ reductionSideEdges 0 H.1.1 ∨ e ∈ reductionSideEdges 1 H.1.2 := fun e => List.mem_append
  constructor
  · have key : ∀ u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2},
        (vertexCode u, vertexCode v) ∈ triangleList H → s(u, v) ∈ triangleSet _ _ := by
      intro u v h
      rw [hl, mem_reductionSideEdges, mem_reductionSideEdges] at h
      rcases h with ⟨i, hi, j, hj, hij, h⟩ | ⟨i, hi, j, hj, hij, h⟩
      · let p : {v // v ∈ H.1.1} := ⟨i, hi⟩
        let q : {v // v ∈ H.1.1} := ⟨j, hj⟩
        have hpq : p < q := hij
        rcases h with h | h | h
        · exact .inl (.inl ⟨p, q, hpq, .inl (sym2_eq_of_code (.x p) (.x q) h)⟩)
        · exact .inl (.inl ⟨p, q, hpq, .inr (sym2_eq_of_code (.x p) (.xx p q hpq) h)⟩)
        · exact .inr (.inl ⟨p, q, hpq, sym2_eq_of_code (.x q) (.xx p q hpq) h⟩)
      · let p : {v // v ∈ H.1.2} := ⟨i, hi⟩
        let q : {v // v ∈ H.1.2} := ⟨j, hj⟩
        have hpq : p < q := hij
        rcases h with h | h | h
        · exact .inl (.inr ⟨p, q, hpq, .inl (sym2_eq_of_code (.y p) (.y q) h)⟩)
        · exact .inl (.inr ⟨p, q, hpq, .inr (sym2_eq_of_code (.y p) (.yy p q hpq) h)⟩)
        · exact .inr (.inr ⟨p, q, hpq, sym2_eq_of_code (.y q) (.yy p q hpq) h⟩)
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

/-- The listed pairs of codes of `crossList H` are the edges of `H`, each from `X` to `Y`. -/
theorem mem_crossList_iff (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    (vertexCode u, vertexCode v) ∈ crossList H ↔ ∃ e ∈ edgeSubtype H, u = .x e.1 ∧ v = .y e.2 := by
  rw [crossList, List.mem_map]
  constructor
  · rintro ⟨⟨i, a⟩, hf, h⟩
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rcases u with u | u | ⟨u, u', hu⟩ | ⟨u, u', hu⟩ <;>
      simp only [vertexCode, Nat.pair_eq_pair] at h₁ <;> try omega
    rcases v with v | v | ⟨v, v', hv⟩ | ⟨v, v', hv⟩ <;>
      simp only [vertexCode, Nat.pair_eq_pair] at h₂ <;> try omega
    refine ⟨(u, v), ?_, rfl, rfl⟩
    simpa [edgeSubtype, ← h₁.2, ← h₂.2] using hf
  · rintro ⟨e, he, rfl, rfl⟩
    exact ⟨_, he, rfl⟩

end Code

/-- The number of the distinct elements of a list. -/
def distinctLength (L : List ℕ) : ℕ :=
  (⟨L, []⟩ : Cslib.Complexity.Graph).distinctVertices.length

/-- The number of the distinct elements of a list is the number of the listed vertices. -/
theorem distinctLength_eq (L : List ℕ) : distinctLength L = Nat.card {v // v ∈ L} := by
  rw [distinctLength, Cslib.Complexity.Graph.length_distinctVertices,
    ← Cslib.Complexity.Graph.natCard_vertexSubtype]

/-- The edge dominating sets of the listed edges are those of the pairs of listed vertices. -/
theorem exists_isEdgeDominating_edges_iff (H : BipartiteData) (K : ℕ) :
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

/-! ### Polynomial time -/

/-- The codes of the vertices of one side are computable in polynomial time. -/
theorem computableInPolyTime_reductionSideVertices (c : ℕ) :
    ComputableInPolyTime (reductionSideVertices c) (encList encNat) (encList encNat) := by
  unfold reductionSideVertices
  fun_prop

/-- The codes of the edges of the triangles of one side are computable in polynomial time. -/
theorem computableInPolyTime_reductionSideEdges (c : ℕ) :
    ComputableInPolyTime (reductionSideEdges c) (encList encNat) encEdges := by
  unfold reductionSideEdges encEdges
  fun_prop

end Peleg1989
