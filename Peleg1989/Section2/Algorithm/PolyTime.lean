module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Peleg1989.Section2.Algorithm.BallGrowing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-! # The algorithm runs in polynomial time

Lists of numbers are encoded in binary. Each operation of the algorithm is a composition of list
operations that are computable in polynomial time. The two loops need a bound on the lengths of
their states. A ball has at most one pair more for each vertex and each step, and the numbers in its
pairs are vertices (`Peleg1989.BallGrowing.length_iterate_growStep_le`). The list of clusters gets
at most one cluster for each vertex.

## Main results

* `Peleg1989.BallGrowing.computableInPolyTime_clusters`: the clusters.
* `Peleg1989.BallGrowing.computableInPolyTime_spannerEdges`: the edges of the spanner.

Both hold for every graph and every test of the growth that are computable in polynomial time from
the input. -/

@[expose] public section

namespace Peleg1989.BallGrowing

open Cslib Cslib.Encoding Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- The encoding of a list of vertices, in binary. -/
abbrev encVerts : List ℕ ↪ List Bool := encList encNat

/-- The encoding of a ball: the list of its vertices with their parents, in binary. -/
abbrev encBall : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

/-- The encoding of a list of clusters, each with its center. -/
abbrev encClusters : List (ℕ × List (ℕ × ℕ)) ↪ List Bool := encList (encProd encNat encBall)

variable {γ : Type} {enc : γ ↪ List Bool}

/-- Adjacency is decided in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_adj {E : γ → List (ℕ × ℕ)} {u v : γ → ℕ}
    (hE : ComputableInPolyTime E enc encBall) (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => adj (E x) (u x) (v x)) enc encBool := by
  unfold adj
  fun_prop

/-- The vertices of a ball are listed in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_verts {B : γ → List (ℕ × ℕ)}
    (hB : ComputableInPolyTime B enc encBall) :
    ComputableInPolyTime (fun x => verts (B x)) enc encVerts := by
  unfold verts
  fun_prop

/-- The boundary of a ball is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_boundary {E : γ → List (ℕ × ℕ)} {R : γ → List ℕ}
    {B : γ → List (ℕ × ℕ)} (hE : ComputableInPolyTime E enc encBall)
    (hR : ComputableInPolyTime R enc encVerts) (hB : ComputableInPolyTime B enc encBall) :
    ComputableInPolyTime (fun x => boundary (E x) (R x) (B x)) enc encVerts := by
  unfold boundary
  fun_prop

/-- The parent of a vertex is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_parent {E : γ → List (ℕ × ℕ)} {B : γ → List (ℕ × ℕ)} {v : γ → ℕ}
    (hE : ComputableInPolyTime E enc encBall) (hB : ComputableInPolyTime B enc encBall)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => parent (E x) (B x) (v x)) enc encNat := by
  unfold parent
  fun_prop

/-- The next ball is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nextBall {E : γ → List (ℕ × ℕ)} {R : γ → List ℕ}
    {B : γ → List (ℕ × ℕ)} (hE : ComputableInPolyTime E enc encBall)
    (hR : ComputableInPolyTime R enc encVerts) (hB : ComputableInPolyTime B enc encBall) :
    ComputableInPolyTime (fun x => nextBall (E x) (R x) (B x)) enc encBall := by
  unfold nextBall
  fun_prop

/-- A step of the growth is computable in polynomial time. -/
theorem computableInPolyTime_growStep {E : γ → List (ℕ × ℕ)} {R : γ → List ℕ}
    {stop : γ → ℕ → ℕ → Bool} {B : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E enc encBall) (hR : ComputableInPolyTime R enc encVerts)
    (hstop : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => stop p.1.1 p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool)
    (hB : ComputableInPolyTime B enc encBall) :
    ComputableInPolyTime (fun x => growStep (E x) (R x) (stop x) (B x)) enc encBall := by
  have hnext := computableInPolyTime_nextBall hE hR hB
  have hlen {A : γ → List (ℕ × ℕ)} (hA : ComputableInPolyTime A enc encBall) :
      ComputableInPolyTime (fun x => (A x).length) enc encNat :=
    unary_to_binary.comp ((length_list _).comp hA)
  exact ite (hstop.comp ((id'.prod (hlen hnext)).prod (hlen hB))) hB hnext

/-- A pair of vertices with codes of length at most `M` has a code of length at most `3 M + 1`. -/
theorem length_encPair_le {q : ℕ × ℕ} {M : ℕ} (h₁ : (encNat q.1).length ≤ M)
    (h₂ : (encNat q.2).length ≤ M) : (encProd encNat encNat q).length ≤ 3 * M + 1 := by
  rw [length_encProd]
  omega

/-- The balls that the growth goes through have codes of polynomial length: each step adds at most
as many pairs as there are vertices, and the parent of a vertex is a vertex of the ball. -/
theorem length_iterate_growStep_le {E : List (ℕ × ℕ)} {R : List ℕ} {stop : ℕ → ℕ → Bool} {c M : ℕ}
    (hR : ∀ v ∈ R, (encNat v).length ≤ M) (hc : (encNat c).length ≤ M) (i : ℕ) :
    ((growStep E R stop)^[i] [(c, c)]).length ≤ 1 + i * R.length ∧
      ∀ q ∈ (growStep E R stop)^[i] [(c, c)],
        (encNat q.1).length ≤ M ∧ (encNat q.2).length ≤ M := by
  induction i with
  | zero => simpa using hc
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize (growStep E R stop)^[i] [(c, c)] = B at ih ⊢
    obtain ⟨hlen, hq⟩ := ih
    unfold growStep
    split_ifs
    · exact ⟨hlen.trans (by rw [Nat.add_mul]; omega), hq⟩
    · constructor
      · have : (boundary E R B).length ≤ R.length := List.length_filter_le _ _
        rw [nextBall, List.length_append, List.length_map, Nat.add_mul]
        omega
      · intro q hqB
        rw [nextBall, List.mem_append, List.mem_map] at hqB
        obtain hqB | ⟨v, hv, rfl⟩ := hqB
        · exact hq q hqB
        · refine ⟨hR v (List.mem_filter.1 hv).1, ?_⟩
          rw [parent]
          cases hf : B.find? fun q => adj E v q.1 with
          | none => simp
          | some q => exact (hq q (List.mem_of_find?_eq_some hf)).1

/-- A bound on the lengths of the codes of the balls around the vertices, for a list of `n` vertices
with codes of length at most `M`. -/
def ballBound (n M : ℕ) : ℕ := (1 + n * n) * (2 * (3 * M + 1) + 1)

/-- The balls that the growth goes through in at most `n` steps have codes of length at most
`ballBound n M`. -/
theorem length_encBall_iterate_le {E : List (ℕ × ℕ)} {R : List ℕ} {stop : ℕ → ℕ → Bool}
    {c n M i : ℕ} (hR : ∀ v ∈ R, (encNat v).length ≤ M) (hc : (encNat c).length ≤ M)
    (hn : R.length ≤ n) (hi : i ≤ n) :
    (encBall ((growStep E R stop)^[i] [(c, c)])).length ≤ ballBound n M := by
  obtain ⟨h₁, h₂⟩ := length_iterate_growStep_le (E := E) (stop := stop) hR hc i
  exact length_encList_le_mul _ (h₁.trans (Nat.add_le_add_left (Nat.mul_le_mul hi hn) 1))
    fun q hq => length_encPair_le (h₂ q hq).1 (h₂ q hq).2

/-- The bound on the lengths of the codes of the balls is polynomial. -/
theorem polyBounded_ballBound {n M : γ → ℕ} (hn : PolyBounded (fun x => (enc x).length) n)
    (hM : PolyBounded (fun x => (enc x).length) M) :
    PolyBounded (fun x => (enc x).length) fun x => ballBound (n x) (M x) := by
  have c := fun m : ℕ => PolyBounded.const (size := fun x : γ => (enc x).length) m
  exact ((c 1).add (hn.mul hn)).mul (((c 2).mul (((c 3).mul hM).add (c 1))).add (c 1))

/-- **The ball around a vertex is computable in polynomial time.** -/
theorem computableInPolyTime_grow {E : γ → List (ℕ × ℕ)} {R : γ → List ℕ}
    {stop : γ → ℕ → ℕ → Bool} {c : γ → ℕ}
    (hE : ComputableInPolyTime E enc encBall) (hR : ComputableInPolyTime R enc encVerts)
    (hstop : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => stop p.1.1 p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => grow (E x) (R x) (stop x) (c x)) enc encBall := by
  have hstep : ComputableInPolyTime
      (fun p : γ × List (ℕ × ℕ) => growStep (E p.1) (R p.1) (stop p.1) p.2)
      (encProd enc encBall) encBall := by
    refine computableInPolyTime_growStep (enc := encProd enc encBall)
      (stop := fun p : γ × List (ℕ × ℕ) => stop p.1) (hE.comp (fst _ _)) (hR.comp (fst _ _)) ?_
      (snd _ _)
    exact hstop.comp (((fst _ _).fst'.fst'.prod (fst _ _).snd').prod (snd _ _))
  unfold grow
  refine iterateWith (encState := encBall) (step := fun x => growStep (E x) (R x) (stop x)) id'
    ((length_list _).comp hR) (by fun_prop) hstep
    (bound := fun x => ballBound (encVerts (R x)).length
      ((encVerts (R x)).length + (encNat (c x)).length))
    (polyBounded_ballBound hR.polyBounded_length
      (hR.polyBounded_length.add hc.polyBounded_length)) fun x i hi => ?_
  have hlen := length_le_length_encList encNat (R x)
  exact length_encBall_iterate_le (fun v hv => (Nat.le_add_right _ _).trans'
    (SizedListEncoding.length_elem_le (encA := encNat) (encL := encVerts) _ v hv))
    (Nat.le_add_left _ _) hlen (hi.trans hlen)

/-- The vertices that remain are listed in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_remaining {X : γ → List ℕ} {L : γ → List (ℕ × List (ℕ × ℕ))}
    (hX : ComputableInPolyTime X enc encVerts) (hL : ComputableInPolyTime L enc encClusters) :
    ComputableInPolyTime (fun x => remaining (X x) (L x)) enc encVerts := by
  unfold remaining
  fun_prop

/-- A step of the partition is computable in polynomial time. -/
theorem computableInPolyTime_addCluster {E : γ → List (ℕ × ℕ)} {X : γ → List ℕ}
    {stop : γ → ℕ → ℕ → Bool} {L : γ → List (ℕ × List (ℕ × ℕ))} {c : γ → ℕ}
    (hE : ComputableInPolyTime E enc encBall) (hX : ComputableInPolyTime X enc encVerts)
    (hstop : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => stop p.1.1 p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool)
    (hL : ComputableInPolyTime L enc encClusters) (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun x => addCluster (E x) (X x) (stop x) (L x) (c x)) enc
      encClusters := by
  have hR := computableInPolyTime_remaining hX hL
  have hgrow := computableInPolyTime_grow hE hR hstop hc
  unfold addCluster
  exact ite_decide (by fun_prop) (listAppend' hL (cons' (hc.prod hgrow) (const []))) hL

/-- **The clusters are computable in polynomial time**, for a graph and a test that are computable
in polynomial time from the input. -/
theorem computableInPolyTime_clusters {g : γ → GraphData} {stop : γ → ℕ → ℕ → Bool}
    (hg : ComputableInPolyTime g enc encGraph)
    (hstop : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => stop p.1.1 p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool) :
    ComputableInPolyTime (fun x => clusters (g x) (stop x)) enc encClusters := by
  have hE : ComputableInPolyTime (fun x => (g x).2) enc encBall := hg.snd'
  have hX : ComputableInPolyTime (fun x => (g x).1.eraseDups) enc encVerts :=
    eraseDupsByWithInput (r := fun _ a b => a == b) hg.fst' (by fun_prop)
  unfold clusters
  refine foldlWithInput_of_bounded_growth (encA := encNat) (encL := encVerts)
    (step := fun x => addCluster (g x).2 (g x).1.eraseDups (stop x)) (const _)
    ⟨hX, ?_, inferInstance, inferInstance⟩
    (growth := fun x => 2 * (2 * (encVerts (g x).1.eraseDups).length + 1 +
      ballBound (encVerts (g x).1.eraseDups).length (encVerts (g x).1.eraseDups).length) + 1)
    ⟨?_, fun x L c hc => ?_⟩
  · refine computableInPolyTime_addCluster (enc := encProd (encProd enc encClusters) encNat)
      (stop := fun p : (γ × List (ℕ × List (ℕ × ℕ))) × ℕ => stop p.1.1)
      (hE.comp (fst _ _).fst') (hX.comp (fst _ _).fst') ?_ (fst _ _).snd' (snd _ _)
    exact hstop.comp (((fst _ _).fst'.fst'.fst'.prod (fst _ _).snd').prod (snd _ _))
  · have c := fun m : ℕ => PolyBounded.const (size := fun x : γ => (enc x).length) m
    exact ((c 2).mul ((((c 2).mul hX.polyBounded_length).add (c 1)).add
      (polyBounded_ballBound hX.polyBounded_length hX.polyBounded_length))).add (c 1)
  · generalize (g x).1.eraseDups = X at hc ⊢
    have hmem : ∀ v ∈ X, (encNat v).length ≤ (encVerts X).length := fun v hv =>
      SizedListEncoding.length_elem_le (encA := encNat) (encL := encVerts) _ v hv
    have hR : (remaining X L).length ≤ (encVerts X).length :=
      (List.length_filter_le _ _).trans (length_le_length_encList encNat X)
    have hball : (encBall (grow (g x).2 (remaining X L) (stop x) c)).length ≤
        ballBound (encVerts X).length (encVerts X).length :=
      length_encBall_iterate_le (fun v hv => hmem v (List.mem_filter.1 hv).1) (hmem c hc) hR hR
    have := hmem c hc
    unfold addCluster
    split_ifs
    · have hL : (encClusters L).length = (encList (encProd encNat encBall) L).length := rfl
      rw [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
        length_delimit, length_encProd]
      dsimp only
      omega
    · omega

/-- Whether an edge joins two balls is decided in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_joins {B B' : γ → List (ℕ × ℕ)} {e : γ → ℕ × ℕ}
    (hB : ComputableInPolyTime B enc encBall) (hB' : ComputableInPolyTime B' enc encBall)
    (he : ComputableInPolyTime e enc (encProd encNat encNat)) :
    ComputableInPolyTime (fun x => joins (B x) (B' x) (e x)) enc encBool := by
  unfold joins
  fun_prop

/-- The pairs of neighboring clusters are listed in polynomial time. -/
theorem computableInPolyTime_neighborPairs {E : γ → List (ℕ × ℕ)}
    {L : γ → List (ℕ × List (ℕ × ℕ))} (hE : ComputableInPolyTime E enc encBall)
    (hL : ComputableInPolyTime L enc encClusters) :
    ComputableInPolyTime (fun x => neighborPairs (E x) (L x)) enc
      (encList (encProd (encProd encNat encBall) (encProd encNat encBall))) := by
  have hC : ComputableInPolyTime
      (fun p : (γ × (ℕ × List (ℕ × ℕ))) × (ℕ × List (ℕ × ℕ)) => p.1.2)
      (encProd (encProd enc (encProd encNat encBall)) (encProd encNat encBall))
      (encProd encNat encBall) := (fst _ _).snd'
  have hD : ComputableInPolyTime
      (fun p : (γ × (ℕ × List (ℕ × ℕ))) × (ℕ × List (ℕ × ℕ)) => p.2)
      (encProd (encProd enc (encProd encNat encBall)) (encProd encNat encBall))
      (encProd encNat encBall) := snd _ _
  have hjoin := anyWithInput (test := fun
      (p : (γ × (ℕ × List (ℕ × ℕ))) × (ℕ × List (ℕ × ℕ))) e => joins p.1.2.2 p.2.2 e)
    (hE.comp (fst _ _).fst') (computableInPolyTime_joins (hC.snd'.comp (fst _ _))
      (hD.snd'.comp (fst _ _)) (snd _ _))
  exact flatMapWithInput hL (mapWithInput (filterWithInput (hL.comp (fst _ _))
    (bool_and' (binary_lt.comp (hC.fst'.prod hD.fst')) hjoin)) (hC.prod hD))

/-- **The edges of the spanner are computable in polynomial time**, for a graph and a test that are
computable in polynomial time from the input. -/
theorem computableInPolyTime_spannerEdges {g : γ → GraphData} {stop : γ → ℕ → ℕ → Bool}
    (hg : ComputableInPolyTime g enc encGraph)
    (hstop : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => stop p.1.1 p.1.2 p.2)
      (encProd (encProd enc encNat) encNat) encBool) :
    ComputableInPolyTime (fun x => spannerEdges (g x) (stop x)) enc encEdges := by
  have hE : ComputableInPolyTime (fun x => (g x).2) enc encBall := hg.snd'
  have hL := computableInPolyTime_clusters hg hstop
  have hP := computableInPolyTime_neighborPairs hE hL
  unfold spannerEdges treesAndJoiningEdges joiningEdges
  refine listAppend' (flatMapWithInput hL ?_) (mapWithInput hP (optionGetDWithInput
    (findWithInput (hE.comp (fst _ _)) ?_) (const _)))
  · fun_prop
  · fun_prop

end Peleg1989.BallGrowing
