module

public import Mathlib.Data.List.GetD
public import Peleg1989.Section3.Algorithm.Construction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.PolyTime.Graph.RotationSystem

/-! # Section 3: the construction of the 5-spanner runs in polynomial time

Numbers are encoded in binary, a list of numbers as a list of their codes, and a node of a clique
tree as the pair of its two lists. Each step of the construction is composed of searches, filters
and maps of lists, which run in polynomial time. The loops need a bound on their states: the
elimination moves vertices from one list to another, the lists of the clique tree have at most as
many entries as there are vertices, and the `i`-th length `p(K)` is at most `i + 1`. -/

@[expose] public section

namespace Peleg1989.ListConstruction

open scoped Cslib.Complexity.Graph.RotationCertificate
open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

attribute [local fun_prop] binary_add' binary_lt' listSet_binary_with

variable {γ : Type} {enc : γ ↪ List Bool}

/-- The encoding of a list of numbers, in binary. -/
abbrev encNats : List ℕ ↪ List Bool := encList encNat

/-- The encoding of a clique tree: the list of its nodes. -/
abbrev encTree : List Node ↪ List Bool := encList (encProd encNats encNats)

/-- The least number of a list is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_leastOf {l : γ → List ℕ} (hl : ComputableInPolyTime l enc encNats) :
    ComputableInPolyTime (fun x => leastOf (l x)) enc encNat := by
  unfold leastOf
  fun_prop

/-- The adjacency of two vertices is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_adjB {E : γ → List (ℕ × ℕ)} {u v : γ → ℕ}
    (hE : ComputableInPolyTime E enc encEdges) (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => adjB (E x) (u x) (v x)) enc encBool := by
  unfold adjB
  unfold encEdges at hE
  fun_prop

/-- The inclusion of two lists is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_subsetB {A B : γ → List ℕ} (hA : ComputableInPolyTime A enc encNats)
    (hB : ComputableInPolyTime B enc encNats) :
    ComputableInPolyTime (fun x => subsetB (A x) (B x)) enc encBool := by
  unfold subsetB
  fun_prop

/-- The existence of a common element of two lists is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_meetsB {A B : γ → List ℕ} (hA : ComputableInPolyTime A enc encNats)
    (hB : ComputableInPolyTime B enc encNats) :
    ComputableInPolyTime (fun x => meetsB (A x) (B x)) enc encBool := by
  unfold meetsB
  fun_prop

/-- The test for a simplicial vertex is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_simplicialB {E : γ → List (ℕ × ℕ)} {S : γ → List ℕ} {v : γ → ℕ}
    (hE : ComputableInPolyTime E enc encEdges) (hS : ComputableInPolyTime S enc encNats)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => simplicialB (E x) (S x) (v x)) enc encBool := by
  unfold simplicialB
  fun_prop

/-- A step of the elimination is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_eliminationStep :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × (List ℕ × List ℕ) => eliminationStep p.1 p.2)
      (encProd encEdges (encProd encNats encNats)) (encProd encNats encNats) := by
  unfold eliminationStep
  fun_prop

/-! ### The elimination -/

/-- Removing a number from a list shortens the code of the list by at least the length that this
number has in it. -/
theorem length_encList_filter_ne {v : ℕ} : ∀ {S : List ℕ}, v ∈ S →
    (encNats (S.filter fun u => decide (u ≠ v))).length + (2 * (encNat v).length + 1) ≤
      (encNats S).length := by
  intro S hv
  induction S with
  | nil => simp at hv
  | cons a S ih =>
    by_cases hav : a = v
    · subst hav
      have h : ((S.filter fun u => decide (u ≠ a)).map fun n => 2 * (encNat n).length + 1).sum ≤
          (S.map fun n => 2 * (encNat n).length + 1).sum :=
        (List.filter_sublist.map _).sum_le_sum (by simp)
      simp only [length_encList, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons] at h ⊢
      omega
    · have := ih (by simpa [Ne.symm hav] using hv)
      simp only [length_encList, List.filter_cons, ne_eq, hav, not_false_eq_true, decide_true,
        ↓reduceIte, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- The elimination runs in polynomial time: the code of its state does not grow. -/
theorem polyTime_elimination :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ => elimination p.1 p.2)
      (encProd encEdges encNats) encNats := by
  unfold elimination
  refine (snd encNats encNats).comp (iterateWith_of_bounded_growth
    (par := fun p : List (ℕ × ℕ) × List ℕ => p.1) (count := fun p => p.2.length)
    (init := fun p => (p.2, [])) (step := eliminationStep) (by fun_prop) (by fun_prop)
    (by fun_prop) polyTime_eliminationStep (growth := fun _ => 0) (.const 0) fun p st => ?_)
  rw [eliminationStep]
  cases h : st.1.find? (simplicialB p.1 st.1) with
  | none => simp
  | some v =>
    have := length_encList_filter_ne (List.mem_of_find?_eq_some h)
    simp only [Option.elim, length_encProd, length_encList, List.map_cons, List.sum_cons]
      at this ⊢
    omega

/-! ### The steps on a clique tree -/

/-- The list of the proper ancestors of a node is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_path {L : γ → List Node} {i : γ → ℕ} (hL : ComputableInPolyTime L enc encTree)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => path (L x) (i x)) enc encNats := by
  unfold path
  fun_prop

/-- The maximal clique of a node is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_clique {L : γ → List Node} {i : γ → ℕ} (hL : ComputableInPolyTime L enc encTree)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => clique (L x) (i x)) enc encNats := by
  unfold clique
  fun_prop

/-- The search for a clique that contains given vertices is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_host {N : γ → List ℕ} {L : γ → List Node} (hN : ComputableInPolyTime N enc encNats)
    (hL : ComputableInPolyTime L enc encTree) :
    ComputableInPolyTime (fun x => host (N x) (L x)) enc encNat := by
  unfold host
  fun_prop

/-- The insertion of a vertex into the clique tree is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_insertVertex {N : γ → List ℕ} {v : γ → ℕ} {L : γ → List Node}
    (hN : ComputableInPolyTime N enc encNats) (hv : ComputableInPolyTime v enc encNat)
    (hL : ComputableInPolyTime L enc encTree) :
    ComputableInPolyTime (fun x => insertVertex (N x) (v x) (L x)) enc encTree := by
  unfold insertVertex
  fun_prop

/-- A step of the fold that builds the clique tree runs in polynomial time. -/
theorem polyTime_treeStep :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × (List ℕ × List Node)) × ℕ =>
      treeStep p.1.1 p.1.2 p.2) (encProd (encProd encEdges (encProd encNats encTree)) encNat)
      (encProd encNats encTree) := by
  unfold treeStep
  fun_prop

/-- The length `p(K)` is computed in polynomial time from the lengths of the nodes before `K`. -/
theorem polyTime_pathLengthStep :
    ComputableInPolyTime (fun p : List Node × List ℕ => pathLengthStep p.1 p.2)
      (encProd encTree encNats) encNat := by
  unfold pathLengthStep
  fun_prop

/-- The tail of the arcs of `A_t(K)` is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_tail {L : γ → List Node} {P : γ → List ℕ} {i : γ → ℕ}
    (hL : ComputableInPolyTime L enc encTree) (hP : ComputableInPolyTime P enc encNats)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => tail (L x) (P x) (i x)) enc encNat := by
  unfold tail
  fun_prop

/-- The leader of a node is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_leader {L : γ → List Node} {P : γ → List ℕ} {i : γ → ℕ}
    (hL : ComputableInPolyTime L enc encTree) (hP : ComputableInPolyTime P enc encNats)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => leader (L x) (P x) (i x)) enc encNat := by
  unfold leader
  fun_prop

/-- The supplier of a node is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_supplier {L : γ → List Node} {P : γ → List ℕ} {i : γ → ℕ}
    (hL : ComputableInPolyTime L enc encTree) (hP : ComputableInPolyTime P enc encNats)
    (hi : ComputableInPolyTime i enc encNat) :
    ComputableInPolyTime (fun x => supplier (L x) (P x) (i x)) enc encNat := by
  unfold supplier
  fun_prop

/-- The shallowest clique that contains a vertex is computed in polynomial time. -/
@[fun_prop]
theorem polyTime_shallowest {L : γ → List Node} {w : γ → ℕ}
    (hL : ComputableInPolyTime L enc encTree) (hw : ComputableInPolyTime w enc encNat) :
    ComputableInPolyTime (fun x => shallowest (L x) (w x)) enc encNat := by
  unfold shallowest
  fun_prop

/-- The edges `E_3` are computed in polynomial time from the clique tree and the lengths `p(K)`. -/
theorem polyTime_edges₃ : ComputableInPolyTime
    (fun p : (List Node × List ℕ) × List ℕ => edges₃ p.1.1 p.1.2 p.2)
    (encProd (encProd encTree encNats) encNats) encEdges := by
  unfold edges₃ encEdges
  fun_prop

/-- The edges `E_4` are computed in polynomial time from the clique tree and the lengths `p(K)`. -/
theorem polyTime_edges₄ : ComputableInPolyTime
    (fun p : List Node × List ℕ => edges₄ p.1 p.2) (encProd encTree encNats) encEdges := by
  unfold edges₄ encEdges
  fun_prop

/-- The component of a vertex is computed in polynomial time. -/
theorem polyTime_component : ComputableInPolyTime
    (fun p : GraphData × ℕ => component p.1 p.2) (encProd encGraph encNat) encNats := by
  have hG : ComputableInPolyTime (fun p : GraphData × ℕ => (⟨p.1.1, p.1.2⟩ : Graph))
      (encProd Peleg1989.encGraph encNat) Cslib.Complexity.encGraph := by
    unfold Peleg1989.encGraph encEdges
    fun_prop
  have hv := Graph.RotationCertificate.computableInPolyTime_componentVertices.comp
    (hG.prod (snd Peleg1989.encGraph encNat))
  unfold component
  exact filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
    (decide_mem (hv.comp (fst _ _)) (snd _ _))

/-! ### Building the clique tree -/

/-- The result of the search `host` is at most the number of nodes. -/
theorem host_le (N : List ℕ) (L : List Node) : host N L ≤ L.length := by
  rw [host]
  cases h : (List.range L.length).find? fun j => subsetB N (clique L j) with
  | none => simp
  | some j => simpa using (List.mem_range.1 (List.mem_of_find?_eq_some h)).le

/-- A node of the clique tree after the insertion of `v` is a node from before, or its clique is
`N ∪ {v}` and its path is that of the host or one entry longer. -/
theorem mem_insertVertex {N : List ℕ} {v : ℕ} {L : List Node} {n : Node}
    (hn : n ∈ insertVertex N v L) : n ∈ L ∨ (n.2 = v :: N ∧
      (n.1 = path L (host N L) ∨ n.1 = path L (host N L) ++ [host N L])) := by
  unfold insertVertex at hn
  split_ifs at hn with h h'
  · subst h
    obtain rfl := List.mem_singleton.1 hn
    exact .inr ⟨rfl, .inl (by simp [path])⟩
  · rcases List.mem_or_eq_of_mem_set hn with hn | rfl
    exacts [.inl hn, .inr ⟨rfl, .inl rfl⟩]
  · rcases List.mem_append.1 hn with hn | hn
    · exact .inl hn
    · obtain rfl := List.mem_singleton.1 hn
      exact .inr ⟨rfl, .inr rfl⟩

/-- The insertion of a vertex adds at most one node. -/
theorem length_insertVertex_le (N : List ℕ) (v : ℕ) (L : List Node) :
    (insertVertex N v L).length ≤ L.length + 1 := by
  unfold insertVertex
  split_ifs <;> simp

/-- The size of the states of the fold that builds the clique tree: after the vertices of `l`, the
lists have at most as many entries as `l`, the vertices are in `l`, and the indices are at most the
length of `l`. -/
structure TreeStateBound (l : List ℕ) (st : List ℕ × List Node) : Prop where
  length_fst : st.1.length ≤ l.length
  mem_fst : ∀ u ∈ st.1, u ∈ l
  length_snd : st.2.length ≤ l.length
  length_path : ∀ n ∈ st.2, n.1.length ≤ l.length
  mem_path : ∀ n ∈ st.2, ∀ k ∈ n.1, k ≤ l.length
  length_clique : ∀ n ∈ st.2, n.2.length ≤ l.length
  mem_clique : ∀ n ∈ st.2, ∀ u ∈ n.2, u ∈ l

/-- The list `path L i` is that of a node of `L`, or it is empty. -/
theorem path_eq_nil_or_mem (L : List Node) (i : ℕ) : path L i = [] ∨ ∃ n ∈ L, path L i = n.1 := by
  by_cases hi : i < L.length
  · exact .inr ⟨L[i], List.getElem_mem hi, by rw [path, List.getD_eq_getElem _ _ hi]⟩
  · exact .inl (by rw [path, List.getD_eq_default _ _ (not_lt.1 hi)])

/-- A step of the fold keeps the bounds. -/
theorem TreeStateBound.step {E : List (ℕ × ℕ)} {l : List ℕ} {st : List ℕ × List Node}
    (h : TreeStateBound l st) (v : ℕ) : TreeStateBound (l ++ [v]) (treeStep E st v) := by
  have hlen : (l ++ [v]).length = l.length + 1 := by simp
  have hpl (j : ℕ) : (path st.2 j).length ≤ l.length := by
    rcases path_eq_nil_or_mem st.2 j with h' | ⟨n, hn, h'⟩
    · simp [h']
    · exact h' ▸ h.length_path n hn
  have hpm (j : ℕ) : ∀ k ∈ path st.2 j, k ≤ l.length := by
    rcases path_eq_nil_or_mem st.2 j with h' | ⟨n, hn, h'⟩
    · simp [h']
    · exact h' ▸ h.mem_path n hn
  have hN : (st.1.filter (adjB E v)).length ≤ l.length :=
    (List.length_filter_le _ _).trans h.length_fst
  have hNm : ∀ u ∈ st.1.filter (adjB E v), u ∈ l := fun u hu => h.mem_fst u (List.mem_filter.1 hu).1
  have hhost := (host_le (st.1.filter (adjB E v)) st.2).trans h.length_snd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [treeStep] using h.length_fst
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · simp
    · exact List.mem_append_left _ (h.mem_fst u hu)
  · rw [hlen]
    exact (length_insertVertex_le _ _ _).trans (Nat.add_le_add_right h.length_snd 1)
  · intro n hn
    rw [hlen]
    rcases mem_insertVertex hn with hn | ⟨-, hn | hn⟩
    · exact (h.length_path n hn).trans (Nat.le_succ _)
    · exact hn ▸ (hpl _).trans (Nat.le_succ _)
    · rw [hn, List.length_append]
      exact Nat.add_le_add_right (hpl _) 1
  · intro n hn k hk
    rw [hlen]
    rcases mem_insertVertex hn with hn | ⟨-, hn | hn⟩
    · exact (h.mem_path n hn k hk).trans (Nat.le_succ _)
    · exact (hpm _ k (hn ▸ hk)).trans (Nat.le_succ _)
    · rcases List.mem_append.1 (hn ▸ hk) with hk | hk
      · exact (hpm _ k hk).trans (Nat.le_succ _)
      · exact (List.mem_singleton.1 hk).le.trans (hhost.trans (Nat.le_succ _))
  · intro n hn
    rw [hlen]
    rcases mem_insertVertex hn with hn | ⟨hn, -⟩
    · exact (h.length_clique n hn).trans (Nat.le_succ _)
    · rw [hn, List.length_cons]
      exact Nat.add_le_add_right hN 1
  · intro n hn u hu
    rcases mem_insertVertex hn with hn | ⟨hn, -⟩
    · exact List.mem_append_left _ (h.mem_clique n hn u hu)
    · rcases List.mem_cons.1 (hn ▸ hu) with rfl | hu
      · simp
      · exact List.mem_append_left _ (hNm u hu)

/-- The binary code of `k` has at most `k` digits. -/
theorem length_encNat_le (k : ℕ) : (encNat k).length ≤ k := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_self k

/-- A bound on the length of the code of a list of `s` numbers whose codes have length at most
`s`. -/
abbrev listBound (s : ℕ) : ℕ := s * (2 * s + 1)

/-- A bound on the length of the code of a state of the fold that builds the clique tree. -/
abbrev treeStateSize (s : ℕ) : ℕ :=
  2 * listBound s + 1 + s * (2 * (2 * listBound s + 1 + listBound s) + 1)

/-- The bounds on a state give a bound on the length of its code. -/
theorem TreeStateBound.length_le {l : List ℕ} {st : List ℕ × List Node} (h : TreeStateBound l st)
    {s : ℕ} (hl : l.length ≤ s) (hs : ∀ u ∈ l, (encNat u).length ≤ s) :
    (encProd encNats encTree st).length ≤ treeStateSize s := by
  have h1 : (encNats st.1).length ≤ listBound s :=
    length_encList_le_mul _ (h.length_fst.trans hl) fun u hu => hs u (h.mem_fst u hu)
  have h2 : (encTree st.2).length ≤ s * (2 * (2 * listBound s + 1 + listBound s) + 1) := by
    refine length_encList_le_mul _ (h.length_snd.trans hl) fun n hn => ?_
    have h3 : (encNats n.1).length ≤ listBound s :=
      length_encList_le_mul _ ((h.length_path n hn).trans hl) fun k hk =>
        (length_encNat_le k).trans ((h.mem_path n hn k hk).trans hl)
    have h4 : (encNats n.2).length ≤ listBound s :=
      length_encList_le_mul _ ((h.length_clique n hn).trans hl) fun u hu =>
        hs u (h.mem_clique n hn u hu)
    rw [length_encProd]
    omega
  rw [length_encProd, treeStateSize]
  omega

/-- The bound `treeStateSize` is polynomial. -/
theorem polyBounded_treeStateSize {size s : γ → ℕ} (h : PolyBounded size s) :
    PolyBounded size fun x => treeStateSize (s x) := by
  have c := fun m : ℕ => PolyBounded.const (size := size) m
  have hb : PolyBounded size fun x => listBound (s x) := h.mul (((c 2).mul h).add (c 1))
  exact (((c 2).mul hb).add (c 1)).add
    (h.mul (((c 2).mul ((((c 2).mul hb).add (c 1)).add hb)).add (c 1)))

/-- The clique tree is built in polynomial time. -/
theorem polyTime_cliqueTree :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × List ℕ => cliqueTree p.1 p.2)
      (encProd encEdges encNats) encTree := by
  unfold cliqueTree
  refine (snd encNats encTree).comp (foldlWith_spec (encA := encNat) (encL := encNats)
    (par := fun p : List (ℕ × ℕ) × List ℕ => p.1) (step := treeStep) (init := fun _ => ([], []))
    (fst _ _) polyTime_elimination (const _) polyTime_treeStep
    (fun _ l st => TreeStateBound l st) (fun _ => ⟨by simp, by simp, by simp, by simp, by simp,
      by simp, by simp⟩) (fun _ _ _ v _ h => h.step v)
    (polyBounded_treeStateSize polyTime_elimination.polyBounded_length) ?_).1
  intro p l st hl h
  exact h.length_le (hl.length_le.trans (length_le_length_encList _ _)) fun u hu =>
    SizedListEncoding.length_elem_le (encA := encNat) (encL := encNats) _ u (hl.subset hu)

/-! ### The lengths and the edges -/

/-- A bound on the elements of a list is a bound on `leastOf`. -/
theorem leastOf_le {l : List ℕ} {b : ℕ} (h : ∀ u ∈ l, u ≤ b) : leastOf l ≤ b := by
  rw [leastOf]
  cases h' : l.find? fun v => l.all fun u => decide (v ≤ u) with
  | none => simp
  | some v => exact h v (List.mem_of_find?_eq_some h')

/-- The `i`-th entry of the list of the lengths `p(K)` is at most `i + 1`, for every list of
nodes. -/
theorem courseOfValuesVal_pathLengthStep_le (L : List Node) (i : ℕ) :
    List.courseOfValuesVal (pathLengthStep L) i ≤ i + 1 := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rw [List.courseOfValuesVal, pathLengthStep]
    split_ifs
    · exact Nat.zero_le _
    · refine Nat.add_le_add_right (leastOf_le fun u hu => ?_) 1
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hu
      by_cases hj : j < i
      · rw [List.getD_courseOfValues _ _ hj]
        exact (ih j hj).trans hj
      · rw [List.getD_eq_default _ _ (by simpa using hj)]
        exact Nat.zero_le _

/-- The lengths `p(K)` are computed in polynomial time. -/
theorem polyTime_pathLengths : ComputableInPolyTime pathLengths encTree encNats := by
  unfold pathLengths
  refine courseOfValuesWithInput (length_list _) polyTime_pathLengthStep
    (((length_list (encProd encNats encNats)).polyBounded).add (.const 1)) fun L i hi => ?_
  exact (length_encNat_le _).trans ((courseOfValuesVal_pathLengthStep_le L i).trans
    (Nat.add_le_add_right hi.le 1))

/-- The edges `E_3 ∪ E_4` are computed in polynomial time from the clique tree. -/
theorem polyTime_treeEdges : ComputableInPolyTime
    (fun p : List Node × List ℕ => treeEdges p.1 p.2) (encProd encTree encNats) encEdges := by
  have hP : ComputableInPolyTime (fun p : List Node × List ℕ => (p.1, pathLengths p.1))
      (encProd encTree encNats) (encProd encTree encNats) :=
    (fst _ _).prod (polyTime_pathLengths.comp (fst _ _))
  unfold treeEdges
  exact listAppend' (polyTime_edges₃.comp (hP.prod (snd _ _))) (polyTime_edges₄.comp hP)

/-- The representatives of the components are computed in polynomial time. -/
theorem polyTime_representatives : ComputableInPolyTime representatives Peleg1989.encGraph
    encNats := by
  have hG : ComputableInPolyTime (fun p : GraphData => (⟨p.1, p.2⟩ : Graph))
      Peleg1989.encGraph Cslib.Complexity.encGraph := by
    unfold Peleg1989.encGraph encEdges
    fun_prop
  unfold representatives
  exact filterWithInput (Graph.computableInPolyTime_distinctVertices.comp hG)
    (allWithInput polyTime_component (binary_le' (snd' (fst _ _)) (snd _ _)))

/-- The construction of the 5-spanner runs in polynomial time. -/
theorem polyTime_spannerEdges : PolyTime spannerEdges Peleg1989.encGraph encEdges := by
  rw [polyTime_iff]
  have hE : ComputableInPolyTime (fun p : GraphData × ℕ => p.1.2)
      (encProd Peleg1989.encGraph encNat) encEdges := by
    unfold Peleg1989.encGraph
    fun_prop
  unfold spannerEdges
  exact flatMapWithInput polyTime_representatives (polyTime_treeEdges.comp
    ((polyTime_cliqueTree.comp (hE.prod polyTime_component)).prod polyTime_component))

end Peleg1989.ListConstruction
