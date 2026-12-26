module

public import Peleg1989.Basic.PolyTime
public import Peleg1989.Section2.Spanner
import Peleg1989.Section2.Verifier
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # Section 2: the spanner problems are in NP

"Membership in NP is immediate": the certificate is the set of the edges of the spanner, and the
verifier checks the criterion of Lemma 2.1.

The certificate marks entries of the edge list. An undirected edge may be listed several times and
in both orientations, and marking one of its entries is enough, so the spanner has at most as many
edges as there are marked entries, and every spanner with `m` edges is given by at most `m` marked
entries (`exists_finset_graph_eq`, `ncard_edgeSet_graph_le`). -/

@[expose] public section

namespace Peleg1989

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-! ### Spanners as sets of entries of the edge list -/

/-- The graph depends only on the set of the listed edges. -/
private theorem graph_congr {V : List ℕ} {E E' : List (ℕ × ℕ)} (h : ∀ e, e ∈ E ↔ e ∈ E') :
    graph (V, E) = graph (V, E') := by
  ext u v
  simp only [graph_adj, h]

/-- The directed graph depends only on the set of the listed arcs. -/
private theorem digraph_congr {V : List ℕ} {E E' : List (ℕ × ℕ)} (h : ∀ e, e ∈ E ↔ e ∈ E') :
    digraph (V, E) = digraph (V, E') := by
  ext u v
  simp only [digraph, h]

/-- A graph has at most as many edges as its edge list has distinct entries. -/
private theorem ncard_edgeSet_graph_le (V : List ℕ) (E : List (ℕ × ℕ)) :
    (graph (V, E)).edgeSet.ncard ≤ E.toFinset.card := by
  rw [← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine (Set.ncard_le_ncard (t := E.toFinset.image fun e => s(e.1, e.2)) ?_
    (Finset.finite_toSet _)).trans ?_
  · rintro _ ⟨e, he, rfl⟩
    induction e with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet, graph_adj] at he
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, List.mem_toFinset, Sym2.map_mk]
      exact he.2.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, Sym2.eq_swap⟩
  · rw [Set.ncard_coe_finset]
    exact Finset.card_image_le

/-- A subgraph is given by entries of the edge list, one for each of its edges. -/
private theorem exists_finset_graph_eq {V : List ℕ} {E : List (ℕ × ℕ)}
    {G : SimpleGraph {v // v ∈ V}} (hG : G ≤ graph (V, E)) :
    ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ E) ∧ S.card ≤ G.edgeSet.ncard ∧
      graph (V, S.toList) = G := by
  classical
  have hrep (e : G.edgeSet) : ∃ p ∈ E, s(p.1, p.2) = Sym2.map Subtype.val e.1 := by
    obtain ⟨e, he⟩ := e
    induction e with
    | _ u v =>
      have h := hG he
      rw [graph_adj] at h
      exact h.2.elim (fun h => ⟨_, h, rfl⟩) fun h => ⟨_, h, Sym2.eq_swap⟩
  choose f hf hfe using hrep
  have : Fintype G.edgeSet := Fintype.ofFinite _
  refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨e, rfl⟩
    exact hf e
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · have hinj := Sym2.map.injective (Subtype.val_injective (p := (· ∈ V)))
    have key (u v : {v // v ∈ V}) (e : G.edgeSet) (h : f e = (u.val, v.val)) : G.Adj u v := by
      have h' := hfe e
      rw [h] at h'
      have : s(u, v) = e.1 := hinj h'
      exact G.mem_edgeSet.1 (this ▸ e.2)
    ext u v
    simp only [graph_adj, Finset.mem_toList, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, ⟨e, he⟩ | ⟨e, he⟩⟩
      · exact key u v e he
      · exact (key v u e he).symm
    · intro h
      refine ⟨Subtype.val_injective.ne h.ne, ?_⟩
      have h' := hfe ⟨s(u, v), h⟩
      rw [Sym2.map_mk, Sym2.eq_iff] at h'
      exact h'.imp (fun h' => ⟨_, Prod.ext h'.1 h'.2⟩) fun h' => ⟨_, Prod.ext h'.1 h'.2⟩

/-- A directed graph has at most as many arcs as its list has distinct entries. -/
private theorem ncard_arcs_digraph_le (V : List ℕ) (E : List (ℕ × ℕ)) :
    (arcs (digraph (V, E))).ncard ≤ E.toFinset.card := by
  rw [← Set.ncard_image_of_injective _
    (Subtype.val_injective.prodMap (Subtype.val_injective (p := (· ∈ V)))), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
  rintro _ ⟨a, ha, rfl⟩
  exact List.mem_toFinset.2 ha.2

/-- A directed subgraph is given by entries of the list of arcs, one for each of its arcs. -/
private theorem exists_finset_digraph_eq {V : List ℕ} {E : List (ℕ × ℕ)}
    {D : Digraph {v // v ∈ V}} (hD : D ≤ digraph (V, E)) :
    ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ E) ∧ S.card ≤ (arcs D).ncard ∧
      digraph (V, S.toList) = D := by
  classical
  have hfin : (arcs D).Finite := Set.toFinite _
  refine ⟨hfin.toFinset.image (Prod.map Subtype.val Subtype.val), ?_, ?_, ?_⟩
  · simp only [Finset.mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨a, ha, rfl⟩
    exact (hD ha).2
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact Finset.card_image_le
  · ext u v
    simp only [digraph, Finset.mem_toList, Finset.mem_image, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨-, ⟨a, b⟩, ha, hab⟩
      obtain rfl : a = u := Subtype.ext (Prod.ext_iff.1 hab).1
      obtain rfl : b = v := Subtype.ext (Prod.ext_iff.1 hab).2
      exact ha
    · exact fun h => ⟨(hD h).1, (u, v), h, rfl⟩

/-! ### The verifiers -/

/-- The check of the entries of the edge list that a certificate marks. -/
private def check (x : (GraphData × ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ x.1.2.1) && decide (1 ≤ x.1.2.2) && decide (x.2.length ≤ x.1.2.2) &&
    Verifier.spans x.1.1.1 (Verifier.bothWays x.1.1.2) (Verifier.bothWays x.2) x.1.2.1

/-- The check of the entries of the list of arcs that a certificate marks. -/
private def checkDirected (x : (GraphData × ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  decide (1 ≤ x.1.2.1) && decide (1 ≤ x.1.2.2) && decide (x.2.length ≤ x.1.2.2) &&
    Verifier.spans x.1.1.1 x.1.1.2 x.2 x.1.2.1

/-- The encoding of the instances, in terms of the encodings of lists, pairs and numbers. -/
private theorem encInstance_eq : encInstance =
    encProd (encProd (encList encNat) (encList (encProd encNat encNat))) (encProd encNat encNat) :=
  rfl

/-- The vertices, the edges, `t` and `m` are read off an instance in polynomial time. -/
private theorem computableInPolyTime_fields :
    ComputableInPolyTime (fun x : GraphData × ℕ × ℕ => x.1.1) encInstance (encList encNat) ∧
    ComputableInPolyTime (fun x : GraphData × ℕ × ℕ => x.1.2) encInstance
      (encList (encProd encNat encNat)) ∧
    ComputableInPolyTime (fun x : GraphData × ℕ × ℕ => x.2.1) encInstance encNat ∧
    ComputableInPolyTime (fun x : GraphData × ℕ × ℕ => x.2.2) encInstance encNat := by
  rw [encInstance_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fun_prop

/-- The conditions on `t`, on `m` and on the number of entries are checked in polynomial time. -/
private theorem computableInPolyTime_bounds {α : Type} {enc : α ↪ List Bool} {t m : α → ℕ}
    {l : α → List (ℕ × ℕ)} (ht : ComputableInPolyTime t enc encNat)
    (hm : ComputableInPolyTime m enc encNat)
    (hl : ComputableInPolyTime l enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun a => decide (1 ≤ t a) && decide (1 ≤ m a) &&
      decide ((l a).length ≤ m a)) enc encBool := by
  fun_prop

private theorem computableInPolyTime_check :
    ComputableInPolyTime check (encProd encInstance (encList (encProd encNat encNat)))
      encBool := by
  obtain ⟨hV, hE, ht, hm⟩ := computableInPolyTime_fields
  have h₁ := ComputableInPolyTime.fst encInstance (encList (encProd encNat encNat))
  have h₂ := ComputableInPolyTime.snd encInstance (encList (encProd encNat encNat))
  exact (computableInPolyTime_bounds (ht.comp h₁) (hm.comp h₁) h₂).bool_and'
    (Verifier.computableInPolyTime_spans (hV.comp h₁)
      (Verifier.computableInPolyTime_bothWays (hE.comp h₁))
      (Verifier.computableInPolyTime_bothWays h₂) (ht.comp h₁))

private theorem computableInPolyTime_checkDirected :
    ComputableInPolyTime checkDirected (encProd encInstance (encList (encProd encNat encNat)))
      encBool := by
  obtain ⟨hV, hE, ht, hm⟩ := computableInPolyTime_fields
  have h₁ := ComputableInPolyTime.fst encInstance (encList (encProd encNat encNat))
  have h₂ := ComputableInPolyTime.snd encInstance (encList (encProd encNat encNat))
  exact (computableInPolyTime_bounds (ht.comp h₁) (hm.comp h₁) h₂).bool_and'
    (Verifier.computableInPolyTime_spans (hV.comp h₁) (hE.comp h₁) h₂ (ht.comp h₁))

/-- The spanner problem is in NP. -/
theorem spannerProblem_mem_NP : SpannerProblem ∈ NP encInstance := by
  have hset : SpannerProblem = {x | ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ x.1.2) ∧
      (1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ S.card ≤ x.2.2 ∧
        IsSpanner (graph x.1) (graph (x.1.1, S.toList)) x.2.1)} := by
    ext x
    constructor
    · rintro ⟨ht, hm, G', hG', hcard⟩
      obtain ⟨S, hS, hSc, rfl⟩ := exists_finset_graph_eq hG'.1
      exact ⟨S, hS, ht, hm, hSc.trans hcard, hG'⟩
    · rintro ⟨S, -, ht, hm, hSc, hG'⟩
      exact ⟨ht, hm, _, hG', ((ncard_edgeSet_graph_le _ _).trans_eq
        (by rw [Finset.toList_toFinset])).trans hSc⟩
  rw [np_eq, hset]
  refine Complexity.mem_NP_of_subsetWitness (encγ := encProd encNat encNat)
    (vs := fun x : GraphData × ℕ × ℕ => x.1.2)
    (P := fun x S => 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ S.card ≤ x.2.2 ∧
      IsSpanner (graph x.1) (graph (x.1.1, S.toList)) x.2.1)
    computableInPolyTime_fields.2.1 computableInPolyTime_check fun x l hl hlE => ?_
  rw [check, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, Verifier.spans_iff_isSpanner hlE,
    List.toFinset_card_of_nodup hl, and_assoc, and_assoc,
    graph_congr (E := l.toFinset.toList) (E' := l) (by simp)]

/-- The spanner problem for `t = 2` and connected graphs is in NP. -/
theorem spannerProblem_two_mem_NP :
    {x ∈ SpannerProblem | x.2.1 = 2 ∧ (graph x.1).Connected} ∈ NP encInstance := by
  have h := spannerProblem_mem_NP
  rw [np_eq] at h ⊢
  refine Complexity.mem_NP_of_guard
    (c := fun x => decide (x.2.1 = 2) && Verifier.connected x.1.1 x.1.2)
    (by rw [encInstance_eq]; fun_prop) h fun x => ?_
  rw [Bool.and_eq_true, decide_eq_true_eq, Verifier.connected_eq_true_iff]
  exact and_comm

/-- The spanner problem for directed graphs is in NP. -/
theorem directedSpannerProblem_mem_NP : DirectedSpannerProblem ∈ NP encInstance := by
  have hset : DirectedSpannerProblem = {x | ∃ S : Finset (ℕ × ℕ), (∀ e ∈ S, e ∈ x.1.2) ∧
      (1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ S.card ≤ x.2.2 ∧
        IsDirectedSpanner (digraph x.1) (digraph (x.1.1, S.toList)) x.2.1)} := by
    ext x
    constructor
    · rintro ⟨ht, hm, D', hD', hcard⟩
      obtain ⟨S, hS, hSc, rfl⟩ := exists_finset_digraph_eq hD'.1
      exact ⟨S, hS, ht, hm, hSc.trans hcard, hD'⟩
    · rintro ⟨S, -, ht, hm, hSc, hD'⟩
      exact ⟨ht, hm, _, hD', ((ncard_arcs_digraph_le _ _).trans_eq
        (by rw [Finset.toList_toFinset])).trans hSc⟩
  rw [np_eq, hset]
  refine Complexity.mem_NP_of_subsetWitness (encγ := encProd encNat encNat)
    (vs := fun x : GraphData × ℕ × ℕ => x.1.2)
    (P := fun x S => 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧ S.card ≤ x.2.2 ∧
      IsDirectedSpanner (digraph x.1) (digraph (x.1.1, S.toList)) x.2.1)
    computableInPolyTime_fields.2.1 computableInPolyTime_checkDirected fun x l hl hlE => ?_
  rw [checkDirected, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq, Verifier.spans_iff_isDirectedSpanner hlE,
    List.toFinset_card_of_nodup hl, and_assoc, and_assoc,
    digraph_congr (E := l.toFinset.toList) (E' := l) (by simp)]

/-- The spanner problem for directed graphs and `t = 2` is in NP. -/
theorem directedSpannerProblem_two_mem_NP :
    {x ∈ DirectedSpannerProblem | x.2.1 = 2} ∈ NP encInstance := by
  have h := directedSpannerProblem_mem_NP
  rw [np_eq] at h ⊢
  refine Complexity.mem_NP_of_guard (c := fun x => decide (x.2.1 = 2))
    (by rw [encInstance_eq]; fun_prop) h fun x => ?_
  rw [decide_eq_true_eq]
  exact and_comm

end Peleg1989
