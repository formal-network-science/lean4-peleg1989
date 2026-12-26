module

public import Peleg1989.Defs
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Foundations.Data.List.SelectDistinct
import Peleg1989.Basic.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair

/-! # Garey and Johnson 1979: edge dominating sets of bipartite graphs

Edge Dominating Set for bipartite graphs is NP-complete. A certificate for membership in NP marks
the edges of the edge dominating set in the list of the edges. Hardness is a reduction from the
satisfiability of formulas in conjunctive normal form, which is NP-complete by the theorem of Cook
and Levin.

## The reduction

Let `φ` be a formula with the clauses `C₀, C₁, …`, over variables that are natural numbers. The
bipartite graph `H` of `φ` (`GadgetEdge`) consists of

* for the variable `0` and each variable `v` of `φ`, a center `var v` with a leaf `varLeaf v` and
  the two neighbors `lit (v, true)` and `lit (v, false)`;
* for each clause `C_j`, a vertex `clause j` with a leaf `clauseLeaf j`;
* for each literal `l` of the clause `C_j`, a center `occ j l` with a leaf `leaf j l`, the neighbor
  `clause j` and a further neighbor `link j l`, which is adjacent to `lit l`.

One side has the vertices `var v`, `clause j`, `link j l` and `leaf j l`, the other the rest. The
bound `K` is the number of centers, which is the number of the edges that join a center to its leaf.
The variable `0` has a center even when it does not occur in `φ`, so that `K ≥ 1`. A literal that a
clause repeats has one center in this clause.

An edge dominating set has an edge at each center, because of the leaf, and no edge joins two
centers. So an edge dominating set of at most `K` edges consists of exactly one edge at each center.
The edge from `clause j` to its leaf is then dominated by an edge from `clause j` to some `occ j l`,
the edge from `link j l` to `lit l` is dominated by the edge from the center of the variable of `l`
to `lit l`, and the assignment that makes `v` true when `var v` is joined to `lit (v, true)`
satisfies `C_j`. Conversely, a satisfying assignment gives the edge dominating set that joins
`var v` to its true literal, and `occ j l` to `clause j` when `l` is true and to `link j l` when `l`
is false. -/

@[expose] public section

namespace External.GareyJohnson1979

open Cslib Cslib.Encoding Peleg1989

/-- The data of a bipartite graph `H = (X, Y, A)`: the list of the vertices of `X`, the list of the
vertices of `Y`, and the list of the edges, each a pair of a vertex of `X` and a vertex of `Y`. The
two sides are disjoint by convention: a number may name a vertex of each. -/
abbrev BipartiteData : Type := (List ℕ × List ℕ) × List (ℕ × ℕ)

/-- The edges of the bipartite graph: the listed pairs of a listed vertex of `X` and a listed vertex
of `Y`. -/
def edges (H : BipartiteData) : Set (ℕ × ℕ) :=
  {e | e ∈ H.2 ∧ e.1 ∈ H.1.1 ∧ e.2 ∈ H.1.2}

/-- `A'` is an edge dominating set of the bipartite graph with the edges `A`: a subset of `A` such
that every edge in `A \ A'` is adjacent to an edge in `A'`. Edges are pairs of a vertex of `X` and a
vertex of `Y`, and two of them are adjacent when they share an endpoint. -/
def IsEdgeDominating {X Y : Type*} (A A' : Set (X × Y)) : Prop :=
  A' ⊆ A ∧ ∀ e ∈ A \ A', ∃ f ∈ A', f.1 = e.1 ∨ f.2 = e.2

/-- An instance is encoded as the lists of the two sides, the list of the edges and the bound, in
binary. -/
def encBipartite : BipartiteData × ℕ ↪ List Bool :=
  encProd (encProd (encProd (encList encNat) (encList encNat)) encEdges) encNat

/-- **Edge Dominating Set** for bipartite graphs: whether `H` has an edge dominating set of size at
most `K`, for an integer `K ≥ 1`. -/
def EdgeDominatingSet : Set (BipartiteData × ℕ) :=
  {x | 1 ≤ x.2 ∧ ∃ A', IsEdgeDominating (edges x.1) A' ∧ A'.ncard ≤ x.2}

namespace EdgeDominatingSet

open Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Edge dominating sets -/

section General

variable {X Y X' Y' : Type*}

/-- An edge of `A'` shares its endpoints with itself, so the condition of an edge dominating set may
be asked of every edge. -/
theorem isEdgeDominating_iff {A A' : Set (X × Y)} :
    IsEdgeDominating A A' ↔ A' ⊆ A ∧ ∀ e ∈ A, ∃ f ∈ A', f.1 = e.1 ∨ f.2 = e.2 := by
  refine and_congr_right fun _ => ⟨fun h e he => ?_, fun h e he => h e he.1⟩
  by_cases he' : e ∈ A'
  exacts [⟨e, he', .inl rfl⟩, h e ⟨he, he'⟩]

/-- Renaming the vertices of the two sides injectively keeps the edge dominating sets. -/
theorem isEdgeDominating_image_iff {f : X → X'} {g : Y → Y'} (hf : f.Injective) (hg : g.Injective)
    {A A' : Set (X × Y)} :
    IsEdgeDominating (Prod.map f g '' A) (Prod.map f g '' A') ↔ IsEdgeDominating A A' := by
  simp only [isEdgeDominating_iff, Set.image_subset_image_iff (hf.prodMap hg), Set.forall_mem_image,
    Set.exists_mem_image, Prod.map_fst, Prod.map_snd, hf.eq_iff, hg.eq_iff]

/-- Renaming the vertices of the two sides injectively keeps the sizes of the edge dominating
sets. -/
theorem exists_isEdgeDominating_image_iff {f : X → X'} {g : Y → Y'} (hf : f.Injective)
    (hg : g.Injective) {A : Set (X × Y)} {K : ℕ} :
    (∃ A', IsEdgeDominating (Prod.map f g '' A) A' ∧ A'.ncard ≤ K) ↔
      ∃ A', IsEdgeDominating A A' ∧ A'.ncard ≤ K := by
  constructor
  · rintro ⟨A', h, hK⟩
    obtain ⟨B, -, rfl⟩ := Set.subset_image_iff.1 h.1
    rw [Set.ncard_image_of_injective _ (hf.prodMap hg)] at hK
    exact ⟨B, (isEdgeDominating_image_iff hf hg).1 h, hK⟩
  · rintro ⟨B, h, hK⟩
    refine ⟨_, (isEdgeDominating_image_iff hf hg).2 h, ?_⟩
    rwa [Set.ncard_image_of_injective _ (hf.prodMap hg)]

end General

/-! ### Membership in NP -/

/-- The listed edges with listed endpoints. -/
def edgeList (H : BipartiteData) : List (ℕ × ℕ) :=
  H.2.filter fun e => decide (e.1 ∈ H.1.1) && decide (e.2 ∈ H.1.2)

/-- The list `edgeList H` has the edges of `H`. -/
theorem mem_edgeList {H : BipartiteData} {e : ℕ × ℕ} : e ∈ edgeList H ↔ e ∈ edges H := by
  simp [edgeList, edges]

/-- The check of a list of edges: the bound is positive, the list is no longer than the bound, and
every edge shares an endpoint with an edge of the list. -/
def check (x : (BipartiteData × ℕ) × List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ x.1.2) && (decide (x.2.length ≤ x.1.2) &&
    (edgeList x.1.1).all fun e => x.2.any fun f => decide (f.1 = e.1) || decide (f.2 = e.2))

private theorem computableInPolyTime_edgeList :
    ComputableInPolyTime (fun x : BipartiteData × ℕ => edgeList x.1) encBipartite
      (encList (encProd encNat encNat)) := by
  unfold edgeList encBipartite encEdges
  fun_prop

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encBipartite (encList (encProd encNat encNat)))
      encBool := by
  have hany : ComputableInPolyTime (fun p : ((BipartiteData × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) =>
      p.1.2.any fun f => decide (f.1 = p.2.1) || decide (f.2 = p.2.2))
      (encProd (encProd encBipartite (encList (encProd encNat encNat))) (encProd encNat encNat))
      encBool := by
    fun_prop
  have hall := ComputableInPolyTime.allWithInput
    (test := fun (x : (BipartiteData × ℕ) × List (ℕ × ℕ)) (e : ℕ × ℕ) =>
      x.2.any fun f => decide (f.1 = e.1) || decide (f.2 = e.2))
    (computableInPolyTime_edgeList.comp
      (ComputableInPolyTime.fst encBipartite (encList (encProd encNat encNat)))) hany
  have hbound : ComputableInPolyTime (fun x : BipartiteData × ℕ => x.2) encBipartite encNat :=
    .snd _ _
  have hbound' := hbound.comp
    (ComputableInPolyTime.fst encBipartite (encList (encProd encNat encNat)))
  have hlength := (ComputableInPolyTime.length_list_binary (encProd encNat encNat)).comp
    (ComputableInPolyTime.snd encBipartite (encList (encProd encNat encNat)))
  exact .bool_and' (.binary_le' (.const 1) hbound')
    (.bool_and' (.binary_le' hlength hbound') hall)

/-- Edge Dominating Set for bipartite graphs is in NP: a certificate marks the edges of the edge
dominating set in the list of the edges. -/
theorem mem_NP : EdgeDominatingSet ∈ NP encBipartite := by
  have hset : EdgeDominatingSet = {x | ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ edgeList x.1) ∧
      (1 ≤ x.2 ∧ S.card ≤ x.2 ∧ ∀ e ∈ edgeList x.1, ∃ f ∈ S, f.1 = e.1 ∨ f.2 = e.2)} := by
    ext ⟨H, K⟩
    simp only [EdgeDominatingSet, isEdgeDominating_iff, Set.mem_ofPred_eq, mem_edgeList]
    constructor
    · rintro ⟨hK, A', ⟨hA, hdom⟩, hcard⟩
      have hfin : A'.Finite := (List.finite_toSet H.2).subset fun e he => (hA he).1
      refine ⟨hfin.toFinset, fun e he => hA (hfin.mem_toFinset.1 he), hK, ?_, ?_⟩
      · rwa [← Set.ncard_eq_toFinset_card A' hfin]
      · simpa only [hfin.mem_toFinset] using hdom
    · rintro ⟨S, hS, hK, hcard, hdom⟩
      exact ⟨hK, S, ⟨hS, hdom⟩, by rwa [Set.ncard_coe_finset]⟩
  rw [np_eq, hset]
  refine Cslib.Complexity.mem_NP_of_subsetWitness (vs := fun x => edgeList x.1)
    (P := fun x S => 1 ≤ x.2 ∧ S.card ≤ x.2 ∧
      ∀ e ∈ edgeList x.1, ∃ f ∈ S, f.1 = e.1 ∨ f.2 = e.2)
    computableInPolyTime_edgeList computableInPolyTime_check fun x l hl _ => ?_
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, List.toFinset_card_of_nodup hl, List.mem_toFinset]

/-! ### The bipartite graph of a formula -/

/-- The vertices of the first side of the graph of a formula. -/
inductive XVertex where
  /-- The center of the variable `v`. -/
  | var (v : ℕ)
  /-- The vertex of the clause with the index `j`. -/
  | clause (j : ℕ)
  /-- The vertex between the center of the literal `l` of the clause `j` and the vertex of `l`. -/
  | link (j : ℕ) (l : Literal ℕ)
  /-- The leaf at the center of the literal `l` of the clause `j`. -/
  | leaf (j : ℕ) (l : Literal ℕ)

/-- The vertices of the second side of the graph of a formula. -/
inductive YVertex where
  /-- The vertex of the literal `l`. -/
  | lit (l : Literal ℕ)
  /-- The leaf at the center of the variable `v`. -/
  | varLeaf (v : ℕ)
  /-- The leaf at the vertex of the clause `j`. -/
  | clauseLeaf (j : ℕ)
  /-- The center of the literal `l` of the clause `j`. -/
  | occ (j : ℕ) (l : Literal ℕ)

open XVertex YVertex

/-- The edges between a center and its leaf. -/
inductive LeafEdge (φ : CNF ℕ) : XVertex × YVertex → Prop
  /-- The leaf of the center of a variable. -/
  | var {v : ℕ} (hv : v ∈ 0 :: φ.vars) : LeafEdge φ (var v, varLeaf v)
  /-- The leaf of the center of a literal of a clause. -/
  | occ {j : ℕ} {c : Clause ℕ} {l : Literal ℕ} (hj : (c, j) ∈ φ.zipIdx) (hl : l ∈ c) :
    LeafEdge φ (leaf j l, occ j l)

/-- The edges of the graph of a formula. -/
inductive GadgetEdge (φ : CNF ℕ) : XVertex × YVertex → Prop
  /-- The edge between a center and its leaf. -/
  | ofLeaf {e : XVertex × YVertex} (he : LeafEdge φ e) : GadgetEdge φ e
  /-- The center of a variable is adjacent to its two literals. -/
  | varLit {v : ℕ} {b : Bool} (hv : v ∈ 0 :: φ.vars) : GadgetEdge φ (var v, lit (v, b))
  /-- The vertex of a clause is adjacent to its leaf. -/
  | clauseLeaf {j : ℕ} {c : Clause ℕ} (hj : (c, j) ∈ φ.zipIdx) :
    GadgetEdge φ (clause j, clauseLeaf j)
  /-- The vertex of a clause is adjacent to the centers of the literals of the clause. -/
  | clauseOcc {j : ℕ} {c : Clause ℕ} {l : Literal ℕ} (hj : (c, j) ∈ φ.zipIdx) (hl : l ∈ c) :
    GadgetEdge φ (clause j, occ j l)
  /-- The linking vertex of a literal of a clause is adjacent to the center of this literal. -/
  | linkOcc {j : ℕ} {c : Clause ℕ} {l : Literal ℕ} (hj : (c, j) ∈ φ.zipIdx) (hl : l ∈ c) :
    GadgetEdge φ (link j l, occ j l)
  /-- The linking vertex of a literal of a clause is adjacent to the vertex of the literal. -/
  | linkLit {j : ℕ} {c : Clause ℕ} {l : Literal ℕ} (hj : (c, j) ∈ φ.zipIdx) (hl : l ∈ c) :
    GadgetEdge φ (link j l, lit l)

/-- The edge from the center of an edge to its leaf. An edge without a center is sent to itself. -/
def toLeaf : XVertex × YVertex → XVertex × YVertex
  | (_, occ j l) => (leaf j l, occ j l)
  | (var v, _) => (var v, varLeaf v)
  | e => e

/-- The edge that an assignment `σ` chooses at the center of an edge: from the center of a variable
to its true literal, and from the center of a literal of a clause to the clause when the literal is
true, and to the linking vertex when it is false. -/
def choice (σ : ℕ → Bool) : XVertex × YVertex → XVertex × YVertex
  | (_, occ j l) => (if σ l.1 = l.2 then clause j else link j l, occ j l)
  | (var v, _) => (var v, lit (v, σ v))
  | e => e

/-- A satisfying assignment gives an edge dominating set with one edge at each center. -/
theorem isEdgeDominating_choice {φ : CNF ℕ} {σ : ℕ → Bool} (h : φ.eval σ = true) :
    IsEdgeDominating {e | GadgetEdge φ e} (choice σ '' {e | LeafEdge φ e}) := by
  have hvar {v : ℕ} (hv : v ∈ 0 :: φ.vars) :
      (var v, lit (v, σ v)) ∈ choice σ '' {e | LeafEdge φ e} := ⟨_, .var hv, rfl⟩
  have hocc {j : ℕ} {c : Clause ℕ} {l : Literal ℕ} (hj : (c, j) ∈ φ.zipIdx) (hl : l ∈ c) :
      (if σ l.1 = l.2 then clause j else link j l, occ j l) ∈ choice σ '' {e | LeafEdge φ e} :=
    ⟨_, .occ hj hl, rfl⟩
  refine isEdgeDominating_iff.2 ⟨?_, ?_⟩
  · rintro _ ⟨_, he, rfl⟩
    cases he with
    | var hv => exact .varLit hv
    | occ hj hl =>
      simp only [choice]
      split_ifs
      exacts [.clauseOcc hj hl, .linkOcc hj hl]
  · intro e he
    cases he with
    | ofLeaf he =>
      cases he with
      | var hv => exact ⟨_, hvar hv, .inl rfl⟩
      | occ hj hl => exact ⟨_, hocc hj hl, .inr rfl⟩
    | varLit hv => exact ⟨_, hvar hv, .inl rfl⟩
    | clauseLeaf hj =>
      obtain ⟨l, hl, hσ⟩ := (Clause.eval_eq_true_iff _ _).1
        ((CNF.eval_eq_true_iff _ _).1 h _ (List.fst_mem_of_mem_zipIdx hj))
      exact ⟨_, hocc hj hl, .inl (ite_eq_left hσ)⟩
    | clauseOcc hj hl => exact ⟨_, hocc hj hl, .inr rfl⟩
    | linkOcc hj hl => exact ⟨_, hocc hj hl, .inr rfl⟩
    | @linkLit j c l hj hl =>
      by_cases hσ : σ l.1 = l.2
      · have hv : l.1 ∈ 0 :: φ.vars :=
          List.mem_cons_of_mem _ (CNF.mem_vars.2 ⟨c, List.fst_mem_of_mem_zipIdx hj, l.2, hl⟩)
        exact ⟨_, hvar hv, .inr (by rw [hσ])⟩
      · exact ⟨_, hocc hj hl, .inl (ite_eq_right hσ)⟩

/-- An edge dominating set with at most as many edges as there are centers gives a satisfying
assignment. -/
theorem satisfiable_of_isEdgeDominating {φ : CNF ℕ} {A' : Set (XVertex × YVertex)}
    (hfin : {e | GadgetEdge φ e}.Finite) (hA : IsEdgeDominating {e | GadgetEdge φ e} A')
    (hK : A'.ncard ≤ {e | LeafEdge φ e}.ncard) : φ.Satisfiable := by
  obtain ⟨hsub, hdom⟩ := isEdgeDominating_iff.1 hA
  have hfin' : A'.Finite := hfin.subset hsub
  -- Each center has an edge of `A'`, because of its leaf.
  have hle : {e | LeafEdge φ e} ⊆ toLeaf '' A' := by
    intro e he
    obtain ⟨f, hf, hfe⟩ := hdom e (.ofLeaf he)
    refine ⟨f, hf, ?_⟩
    have hfE : GadgetEdge φ f := hsub hf
    cases he <;> cases hfE <;> try cases ‹LeafEdge φ _›
    all_goals simp_all [toLeaf]
  -- By the number of the edges, `A'` consists of exactly one edge at each center.
  have himage : {e | LeafEdge φ e} = toLeaf '' A' :=
    Set.eq_of_subset_of_ncard_le hle ((Set.ncard_image_le hfin').trans hK) (hfin'.image _)
  have hinj : Set.InjOn toLeaf A' := Set.injOn_of_ncard_image_eq
    ((Set.ncard_image_le hfin').antisymm (himage ▸ hK)) hfin'
  have hleaf {f : XVertex × YVertex} (hf : f ∈ A') : LeafEdge φ (toLeaf f) := by
    have h := Set.mem_image_of_mem toLeaf hf
    rwa [← himage] at h
  classical
  refine ⟨fun v => decide ((var v, lit (v, true)) ∈ A'), (CNF.eval_eq_true_iff _ _).2 fun c hc =>
    (Clause.eval_eq_true_iff _ _).2 ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, (c, j) ∈ φ.zipIdx := by
    simpa only [List.mk_mem_zipIdx_iff_getElem?] using List.mem_iff_getElem?.1 hc
  -- The edge at the leaf of the clause is dominated by an edge to the center of a literal.
  obtain ⟨l, hl, hcl⟩ : ∃ l ∈ c, (clause j, occ j l) ∈ A' := by
    obtain ⟨f, hf, hfe⟩ := hdom _ (.clauseLeaf hj)
    have hE : GadgetEdge φ f := hsub hf
    have hL := hleaf hf
    cases hE with
    | ofLeaf he => cases he <;> simp at hfe
    | clauseLeaf _ => cases hL
    | @clauseOcc j' c' l hj' hl =>
      obtain rfl : j' = j := by simpa using hfe
      rw [List.mk_mem_zipIdx_iff_getElem?] at hj hj'
      obtain rfl : c' = c := Option.some.inj (hj'.symm.trans hj)
      exact ⟨l, hl, hf⟩
    | _ => simp at hfe
  -- The edge from the linking vertex to the literal is dominated at the center of the variable.
  have hvl : (var l.1, lit l) ∈ A' := by
    obtain ⟨g, hg, hge⟩ := hdom _ (.linkLit hj hl)
    have hE : GadgetEdge φ g := hsub hg
    have hL := hleaf hg
    cases hE with
    | ofLeaf he => cases he <;> simp at hge
    | @varLit v b _ =>
      obtain rfl : (v, b) = l := by simpa using hge
      exact hg
    | @linkOcc j' c' l' _ _ =>
      obtain ⟨rfl, rfl⟩ : j' = j ∧ l' = l := by simpa using hge
      simpa using hinj hg hcl rfl
    | linkLit _ _ => cases hL
    | _ => simp at hge
  refine ⟨l, hl, ?_⟩
  obtain ⟨v, b⟩ := l
  cases b with
  | true => exact decide_eq_true hvl
  | false => exact decide_eq_false fun h => by simpa using hinj h hvl rfl

/-! ### The reduction on encoded instances -/

/-- The list of the edges between a center and its leaf. -/
def leafEdges (φ : CNF ℕ) : List (XVertex × YVertex) :=
  ((0 :: φ.vars).map fun v => (var v, varLeaf v)) ++
    φ.zipIdx.flatMap fun p => p.1.map fun l => (leaf p.2 l, occ p.2 l)

/-- The list of the edges that do not end in the leaf of a center. -/
def innerEdges (φ : CNF ℕ) : List (XVertex × YVertex) :=
  ((0 :: φ.vars).flatMap fun v => [(var v, lit (v, true)), (var v, lit (v, false))]) ++
    φ.zipIdx.flatMap fun p => (clause p.2, clauseLeaf p.2) :: p.1.flatMap fun l =>
      [(clause p.2, occ p.2 l), (link p.2 l, occ p.2 l), (link p.2 l, lit l)]

/-- The list `leafEdges φ` has the edges between a center and its leaf. -/
theorem mem_leafEdges {φ : CNF ℕ} {e : XVertex × YVertex} : e ∈ leafEdges φ ↔ LeafEdge φ e := by
  simp only [leafEdges, List.mem_append, List.mem_map, List.mem_flatMap]
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨⟨c, j⟩, hj, l, hl, rfl⟩)
    exacts [.var hv, .occ hj hl]
  · rintro (hv | ⟨hj, hl⟩)
    exacts [.inl ⟨_, hv, rfl⟩, .inr ⟨_, hj, _, hl, rfl⟩]

/-- The two lists together have the edges of the graph of the formula. -/
theorem mem_leafEdges_append_innerEdges {φ : CNF ℕ} {e : XVertex × YVertex} :
    e ∈ leafEdges φ ++ innerEdges φ ↔ GadgetEdge φ e := by
  rw [List.mem_append, mem_leafEdges]
  simp only [innerEdges, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro (he | ⟨v, hv, rfl | rfl⟩ | ⟨⟨c, j⟩, hj, rfl | ⟨l, hl, rfl | rfl | rfl⟩⟩)
    exacts [.ofLeaf he, .varLit (List.mem_cons.2 hv), .varLit (List.mem_cons.2 hv), .clauseLeaf hj,
      .clauseOcc hj hl, .linkOcc hj hl, .linkLit hj hl]
  · intro he
    cases he with
    | ofLeaf he => exact .inl he
    | @varLit v b hv =>
      refine .inr (.inl ⟨v, List.mem_cons.1 hv, ?_⟩)
      cases b
      exacts [.inr rfl, .inl rfl]
    | clauseLeaf hj => exact .inr (.inr ⟨_, hj, .inl rfl⟩)
    | clauseOcc hj hl => exact .inr (.inr ⟨_, hj, .inr ⟨_, hl, .inl rfl⟩⟩)
    | linkOcc hj hl => exact .inr (.inr ⟨_, hj, .inr ⟨_, hl, .inr (.inl rfl)⟩⟩)
    | linkLit hj hl => exact .inr (.inr ⟨_, hj, .inr ⟨_, hl, .inr (.inr rfl)⟩⟩)

/-- The number of a literal. -/
def codeLit (l : Literal ℕ) : ℕ := Nat.pair l.1 l.2.toNat

/-- The numbers of the vertices of the first side. -/
def codeX : XVertex → ℕ
  | var v => Nat.pair 0 v
  | clause j => Nat.pair 1 j
  | link j l => Nat.pair 2 (Nat.pair j (codeLit l))
  | leaf j l => Nat.pair 3 (Nat.pair j (codeLit l))

/-- The numbers of the vertices of the second side. -/
def codeY : YVertex → ℕ
  | lit l => Nat.pair 0 (codeLit l)
  | varLeaf v => Nat.pair 1 v
  | clauseLeaf j => Nat.pair 2 j
  | occ j l => Nat.pair 3 (Nat.pair j (codeLit l))

/-- Different literals have different numbers. -/
theorem codeLit_injective : codeLit.Injective := by
  rintro ⟨v, b⟩ ⟨v', b'⟩ h
  obtain ⟨rfl, h⟩ := Nat.pair_eq_pair.1 h
  cases b <;> cases b' <;> simp_all

/-- Different vertices of the first side have different numbers. -/
theorem codeX_injective : codeX.Injective := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;>
    simp_all [codeX, Nat.pair_eq_pair, codeLit_injective.eq_iff]

/-- Different vertices of the second side have different numbers. -/
theorem codeY_injective : codeY.Injective := by
  rintro (_ | _ | _ | _) (_ | _ | _ | _) h <;>
    simp_all [codeY, Nat.pair_eq_pair, codeLit_injective.eq_iff]

/-- The instance with the listed edges, whose vertices are the endpoints of the edges, and with the
number of the distinct edges of the first list as the bound. -/
def ofEdges (l m : List (ℕ × ℕ)) : BipartiteData × ℕ :=
  ((((l ++ m).map Prod.fst, (l ++ m).map Prod.snd), l ++ m),
    (Cslib.Complexity.selectDistinct l (List.replicate l.length true)).length)

/-- **The reduction**: the graph of a formula, with its vertices numbered, and the number of the
centers. -/
def ofCNF (φ : CNF ℕ) : BipartiteData × ℕ :=
  ofEdges ((leafEdges φ).map (Prod.map codeX codeY)) ((innerEdges φ).map (Prod.map codeX codeY))

/-- The edges of the instance with the listed edges are the listed ones. -/
theorem edges_ofEdges (l m : List (ℕ × ℕ)) : edges (ofEdges l m).1 = {e | e ∈ l ++ m} := by
  ext e
  simp only [edges, ofEdges, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun he => ⟨List.mem_map_of_mem he, List.mem_map_of_mem he⟩

/-- The edges of the instance of a formula are those of its graph, numbered. -/
theorem edges_ofCNF (φ : CNF ℕ) :
    edges (ofCNF φ).1 = Prod.map codeX codeY '' {e | GadgetEdge φ e} := by
  rw [ofCNF, edges_ofEdges]
  ext e
  simp only [← List.map_append, List.mem_map, mem_leafEdges_append_innerEdges, Set.mem_ofPred_eq,
    Set.mem_image]

/-- The bound of the instance of a formula is the number of the centers. -/
theorem bound_ofCNF (φ : CNF ℕ) : (ofCNF φ).2 = {e | LeafEdge φ e}.ncard := by
  have h : {e | LeafEdge φ e} = {e | e ∈ leafEdges φ} := Set.ext fun _ => mem_leafEdges.symm
  rw [ofCNF, ofEdges, Cslib.Complexity.length_selectDistinct_replicate,
    ← Set.ncard_coe_finset, List.coe_toFinset, h,
    ← Set.ncard_image_of_injective _ (codeX_injective.prodMap codeY_injective)]
  refine congrArg Set.ncard (Set.ext fun e => ?_)
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]

/-- **Correctness of the reduction**: the graph of a formula has an edge dominating set with at most
as many edges as there are centers exactly when the formula is satisfiable. -/
theorem ofCNF_mem_iff (φ : CNF ℕ) : ofCNF φ ∈ EdgeDominatingSet ↔ φ ∈ Cslib.Complexity.SAT := by
  have hfin : {e | GadgetEdge φ e}.Finite := by
    refine (List.finite_toSet (leafEdges φ ++ innerEdges φ)).subset fun e he => ?_
    exact mem_leafEdges_append_innerEdges.2 he
  have hfin' : {e | LeafEdge φ e}.Finite := hfin.subset fun _ => .ofLeaf
  have hpos : 1 ≤ {e | LeafEdge φ e}.ncard :=
    (Set.ncard_pos hfin').2 ⟨_, .var (List.mem_cons_self (a := 0))⟩
  rw [EdgeDominatingSet, Set.mem_ofPred_eq, edges_ofCNF, bound_ofCNF,
    exists_isEdgeDominating_image_iff codeX_injective codeY_injective, and_iff_right hpos]
  constructor
  · rintro ⟨A', hA, hK⟩
    exact satisfiable_of_isEdgeDominating hfin hA hK
  · rintro ⟨σ, hσ⟩
    exact ⟨_, isEdgeDominating_choice hσ, Set.ncard_image_le hfin'⟩

private theorem computableInPolyTime_leafEdges :
    ComputableInPolyTime (fun φ : CNF ℕ => (leafEdges φ).map (Prod.map codeX codeY))
      Cslib.Complexity.encCNF (encList (encProd encNat encNat)) := by
  have hbit : ComputableInPolyTime Bool.toNat encBool encNat := .of_finite _
  have hindex := ComputableInPolyTime.unary_to_binary
  simp only [leafEdges, List.map_append, List.map_map, List.map_flatMap, Function.comp_def,
    Prod.map, codeX, codeY, codeLit]
  unfold Cslib.Complexity.encCNF
  fun_prop

private theorem computableInPolyTime_innerEdges :
    ComputableInPolyTime (fun φ : CNF ℕ => (innerEdges φ).map (Prod.map codeX codeY))
      Cslib.Complexity.encCNF (encList (encProd encNat encNat)) := by
  have hbit : ComputableInPolyTime Bool.toNat encBool encNat := .of_finite _
  have hindex := ComputableInPolyTime.unary_to_binary
  simp only [innerEdges, List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    Prod.map, codeX, codeY, codeLit]
  unfold Cslib.Complexity.encCNF
  fun_prop

/-- The reduction is computable in polynomial time. -/
theorem computableInPolyTime_ofCNF :
    ComputableInPolyTime ofCNF Cslib.Complexity.encCNF encBipartite := by
  have h (l m : CNF ℕ → List (ℕ × ℕ))
      (hl : ComputableInPolyTime l Cslib.Complexity.encCNF (encList (encProd encNat encNat)))
      (hm : ComputableInPolyTime m Cslib.Complexity.encCNF (encList (encProd encNat encNat))) :
      ComputableInPolyTime (fun φ => ofEdges (l φ) (m φ)) Cslib.Complexity.encCNF
        encBipartite := by
    have hmask : ComputableInPolyTime (fun φ => List.replicate (l φ).length true)
        Cslib.Complexity.encCNF Encoding.encBits :=
      (ComputableInPolyTime.of_eq (f := fun n => List.replicate n true) (encIn := encUnary)
        (encOut := Encoding.encBits) fun _ => rfl).comp
          ((ComputableInPolyTime.length_list _).comp hl)
    have hdistinct := (Cslib.Complexity.computableInPolyTime_selectDistinct
      (encProd encNat encNat)).comp (hl.prod hmask)
    have hbound := (ComputableInPolyTime.length_list_binary (encProd encNat encNat)).comp hdistinct
    have hgraph : ComputableInPolyTime
        (fun φ => (((l φ ++ m φ).map Prod.fst, (l φ ++ m φ).map Prod.snd), l φ ++ m φ))
        Cslib.Complexity.encCNF
        (encProd (encProd (encList encNat) (encList encNat))
          (encList (encProd encNat encNat))) := by
      fun_prop
    exact hgraph.prod hbound
  exact h _ _ computableInPolyTime_leafEdges computableInPolyTime_innerEdges

/-- Edge Dominating Set for bipartite graphs is NP-hard. -/
theorem npHard : Cslib.Complexity.NPHard encBipartite EdgeDominatingSet :=
  Cslib.Complexity.CookLevin.SAT_npHard.trans
    ⟨ofCNF, computableInPolyTime_ofCNF, fun φ => (ofCNF_mem_iff φ).symm⟩

end EdgeDominatingSet

/-- **Edge Dominating Set** (`ext:gt2`) for bipartite graphs is NP-complete, a result that the paper
cites from Garey and Johnson (1979), as problem (GT2).

Proof (not necessarily the source's): a reduction from the satisfiability of formulas in conjunctive
normal form (`EdgeDominatingSet.ofCNF`), with one center for each variable and for each literal of
each clause; an edge dominating set within the bound has exactly one edge at each center, and this
choice of the edges at the centers of the variables is an assignment. -/
theorem edgeDominatingSet_npComplete : NPComplete encBipartite EdgeDominatingSet :=
  (npComplete_iff _ _).2 ⟨EdgeDominatingSet.mem_NP, EdgeDominatingSet.npHard⟩

end External.GareyJohnson1979
