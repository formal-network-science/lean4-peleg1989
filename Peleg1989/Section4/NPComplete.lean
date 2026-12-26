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

/-- The directed version of `G(H)`, by the lists of the codes of its vertices and of its arcs: the
vertices of `G(H)`, the edges of `H` from `X` to `Y`, and both directions of the edges `E_{xy}`. -/
def directedReductionData (H : BipartiteData) : GraphData :=
  ((reductionData H).1, crossList H ++
    (triangleList H ++ (triangleList H).map fun e => (e.2, e.1)))

section Code

variable (H : BipartiteData)

/-- The listed pairs of codes are the arcs of the directed version of `G(H)`. -/
private theorem mem_arcs_iff (u v : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2}) :
    (vertexCode u, vertexCode v) ∈ (directedReductionData H).2 ↔
      (directedReductionGraph (edgeSubtype H)).Adj u v := by
  rw [directedReductionGraph_adj_iff, ← mem_triangleList_iff, directedReductionData,
    List.mem_append, List.mem_append, List.mem_map, mem_crossList_iff]
  refine or_congr_right (or_congr_right ⟨?_, fun h => ⟨_, h, rfl⟩⟩)
  rintro ⟨⟨a, b⟩, h, h'⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
  exact h

/-- The listed directed graph is the directed version of `G(H)`. -/
private theorem exists_isDirectedSpanner_directedReductionData_iff (m : ℕ) :
    (∃ D', IsDirectedSpanner (digraph (directedReductionData H)) D' 2 ∧ (arcs D').ncard ≤ m) ↔
      ∃ D', IsDirectedSpanner (directedReductionGraph (edgeSubtype H)) D' 2 ∧
        (arcs D').ncard ≤ m := by
  let e : Vertex {v // v ∈ H.1.1} {v // v ∈ H.1.2} ≃ {v // v ∈ (directedReductionData H).1} :=
    Equiv.ofBijective (fun v => ⟨vertexCode v, (mem_reductionData_vertices H).2 ⟨v, rfl⟩⟩)
      ⟨fun u v h => vertexCode_injective (congrArg Subtype.val h), fun ⟨_, hn⟩ => by
        obtain ⟨v, rfl⟩ := (mem_reductionData_vertices H).1 hn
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

/-- **Correctness of the reduction.** -/
theorem directedInstance_mem_iff (x : BipartiteData × ℕ) :
    directedInstance x ∈ DirectedSpannerProblem ↔ x ∈ EdgeDominatingSet := by
  obtain ⟨H, K⟩ := x
  simp only [directedInstance, DirectedSpannerProblem, EdgeDominatingSet, Set.mem_ofPred_eq,
    Nat.cast_ofNat]
  rw [exists_isDirectedSpanner_directedReductionData_iff, exists_isEdgeDominating_edges_iff,
    ← exists_isDirectedSpanner_two_iff, distinctLength_eq, distinctLength_eq]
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
  have hA : ComputableInPolyTime (fun x : BipartiteData × ℕ => crossList x.1) encBipartite
      encEdges := by
    unfold crossList encBipartite encEdges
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
