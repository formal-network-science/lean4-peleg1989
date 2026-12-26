module

public import Peleg1989.Basic.PolyTime
public import Peleg1989.Section2.Spanner
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! # Section 2: a polynomial-time test of the edge criterion

The verifiers of the spanner problems test the criterion of Lemma 2.1: every edge `(u, v)` of the
graph has `dist(u, v, G') ≤ t`. The vertices at distance at most `n` from `u` are found by breadth
first search (`Verifier.ball`), on a directed graph given by the list `V` of its vertices and the
list `A` of its arcs; an undirected edge is a pair of opposite arcs (`Verifier.bothWays`). The
number `t` is written in binary, so the search cannot make `t` passes: it stops after `|V|` passes,
which reach every vertex that can be reached (`Verifier.mem_ball_min`).

The lists may contain repetitions, loops, and arcs with an unlisted end. -/

@[expose] public section

namespace Peleg1989.Verifier

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-! ### Breadth first search -/

/-- One pass of the search: the listed vertices that are in `s` or are the head of an arc whose tail
is in `s`. -/
def searchStep (V : List ℕ) (A : List (ℕ × ℕ)) (s : List ℕ) : List ℕ :=
  V.filter fun v => decide (v ∈ s) || A.any fun a => decide (a.2 = v) && decide (a.1 ∈ s)

/-- The vertices at distance at most `n` from `u` in the directed graph with the vertices `V` and
the arcs `A`, found by `n` passes of the search. -/
def ball (V : List ℕ) (A : List (ℕ × ℕ)) (u n : ℕ) : List ℕ :=
  (searchStep V A)^[n] (V.filter fun v => decide (v = u))

/-- The search makes its passes one after the other. -/
theorem ball_succ (V : List ℕ) (A : List (ℕ × ℕ)) (u n : ℕ) :
    ball V A u (n + 1) = searchStep V A (ball V A u n) :=
  Function.iterate_succ_apply' _ _ _

/-- The search keeps the order of the list of vertices. -/
theorem ball_sublist (V : List ℕ) (A : List (ℕ × ℕ)) (u n : ℕ) : (ball V A u n).Sublist V := by
  cases n with
  | zero => exact List.filter_sublist
  | succ n => rw [ball_succ]; exact List.filter_sublist

/-- A pass keeps the vertices of `s` and adds the heads of the arcs that leave `s`. -/
theorem mem_searchStep {V : List ℕ} {A : List (ℕ × ℕ)} {s : List ℕ} {v : ℕ} :
    v ∈ searchStep V A s ↔ v ∈ V ∧ (v ∈ s ∨ ∃ w ∈ s, (w, v) ∈ A) := by
  simp only [searchStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true]
  refine and_congr_right fun _ => or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨w, _⟩, ha, rfl, hw⟩
    exact ⟨w, hw, ha⟩
  · rintro ⟨w, hw, ha⟩
    exact ⟨(w, v), ha, rfl, hw⟩

/-- A directed walk of `n + 1` arcs is a directed walk of `n` arcs followed by an arc. -/
theorem hasWalk_succ_iff {V : Type*} {D : Digraph V} {n : ℕ} {u v : V} :
    HasWalk D (n + 1) u v ↔ ∃ w, HasWalk D n u w ∧ D.Adj w v := by
  constructor
  · induction n generalizing u with
    | zero =>
      rintro ⟨w, huw, rfl⟩
      exact ⟨u, rfl, huw⟩
    | succ n ih =>
      rintro ⟨x, hux, hxv⟩
      obtain ⟨w, hxw, hwv⟩ := ih hxv
      exact ⟨w, ⟨x, hux, hxw⟩, hwv⟩
  · rintro ⟨w, huw, hwv⟩
    exact huw.append (hasWalk_one.2 hwv)

/-- The search finds the vertices at distance at most `n`. -/
theorem mem_ball {x : GraphData} {u v : {v // v ∈ x.1}} {n : ℕ} :
    v.val ∈ ball x.1 x.2 u n ↔ ∃ k ≤ n, HasWalk (digraph x) k u v := by
  induction n generalizing v with
  | zero =>
    simp only [ball, Function.iterate_zero_apply, List.mem_filter, v.2, true_and,
      decide_eq_true_eq, Nat.le_zero, exists_eq_left, HasWalk]
    exact ⟨fun h => Subtype.ext h.symm, fun h => h ▸ rfl⟩
  | succ n ih =>
    rw [ball_succ, mem_searchStep]
    constructor
    · rintro ⟨-, hv | ⟨w, hw, hwv⟩⟩
      · obtain ⟨k, hk, h⟩ := ih.1 hv
        exact ⟨k, hk.trans n.le_succ, h⟩
      · have hwV : w ∈ x.1 := (ball_sublist _ _ _ _).subset hw
        obtain ⟨k, hk, h⟩ := ih (v := ⟨w, hwV⟩).1 hw
        by_cases hne : (⟨w, hwV⟩ : {v // v ∈ x.1}) = v
        · exact ⟨k, hk.trans n.le_succ, hne ▸ h⟩
        · exact ⟨k + 1, Nat.succ_le_succ hk, hasWalk_succ_iff.2 ⟨_, h, hne, hwv⟩⟩
    · rintro ⟨k, hk, h⟩
      refine ⟨v.2, ?_⟩
      rcases k with _ | k
      · exact .inl (ih.2 ⟨0, n.zero_le, h⟩)
      · obtain ⟨w, hw, hwv⟩ := hasWalk_succ_iff.1 h
        exact .inr ⟨w, ih.2 ⟨k, Nat.le_of_succ_le_succ hk, hw⟩, hwv.2⟩

/-- A pass loses no vertex. -/
theorem ball_subset_succ (V : List ℕ) (A : List (ℕ × ℕ)) (u n : ℕ) :
    ball V A u n ⊆ ball V A u (n + 1) := fun v hv => by
  rw [ball_succ, mem_searchStep]
  exact ⟨(ball_sublist _ _ _ _).subset hv, .inl hv⟩

/-- A pass that finds no new vertex is followed by passes that find no new vertex, so `|V|` passes
find every vertex that some number of passes finds. -/
theorem mem_ball_of_length_le {V : List ℕ} {A : List (ℕ × ℕ)} {u v n : ℕ} (hn : V.length ≤ n) :
    v ∈ ball V A u n ↔ v ∈ ball V A u V.length := by
  let B (n : ℕ) : Finset ℕ := (ball V A u n).toFinset
  have hsub (n : ℕ) : B n ⊆ B (n + 1) := fun w hw =>
    List.mem_toFinset.2 (ball_subset_succ V A u n (List.mem_toFinset.1 hw))
  have hmono : Monotone B := monotone_nat_of_le_succ hsub
  have hcard : (B n).card = (B V.length).card := by
    refine Nat.stabilises_of_monotone (f := fun n => (B n).card)
      (fun _ _ h => Finset.card_le_card (hmono h)) (fun m => ?_) (fun m hm => ?_) hn
    · exact (List.toFinset_card_le _).trans (ball_sublist V A u m).length_le
    · have heq : B m = B (m + 1) := Finset.eq_of_subset_of_card_le (hsub m) hm.ge
      have hmem (w : ℕ) : w ∈ ball V A u m ↔ w ∈ ball V A u (m + 1) := by
        simpa only [B, List.mem_toFinset] using Finset.ext_iff.1 heq w
      refine congrArg Finset.card (Finset.ext fun w => ?_)
      simp only [B, List.mem_toFinset]
      rw [ball_succ V A u m, ball_succ V A u (m + 1), mem_searchStep, mem_searchStep]
      simp only [hmem]
  have heq : B V.length = B n := Finset.eq_of_subset_of_card_le (hmono hn) hcard.le
  simpa only [B, List.mem_toFinset] using (Finset.ext_iff.1 heq v).symm

/-- The search may stop after `|V|` passes. -/
theorem mem_ball_min {V : List ℕ} {A : List (ℕ × ℕ)} {u v n : ℕ} :
    v ∈ ball V A u (min V.length n) ↔ v ∈ ball V A u n := by
  rcases le_total V.length n with h | h
  · rw [min_eq_left h, mem_ball_of_length_le h]
  · rw [min_eq_right h]

/-! ### The edge criterion -/

/-- The test of Lemma 2.1: for every arc of `E` with listed ends, the arcs of `A` lead from its
tail to its head within `t` steps. -/
def spans (V : List ℕ) (E A : List (ℕ × ℕ)) (t : ℕ) : Bool :=
  E.all fun e => !(decide (e.1 ∈ V) && decide (e.2 ∈ V)) ||
    decide (e.2 ∈ ball V A e.1 (min V.length t))

/-- The test accepts when every arc of `(V, E)` is replaced by a walk of at most `t` arcs of `A`. -/
theorem spans_eq_true_iff {V : List ℕ} {E A : List (ℕ × ℕ)} {t : ℕ} :
    spans V E A t = true ↔ ∀ u v : {v // v ∈ V}, (digraph (V, E)).Adj u v →
      ∃ k ≤ t, HasWalk (digraph (V, A)) k u v := by
  simp only [spans, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, mem_ball_min]
  constructor
  · intro h u v huv
    have h' := (h _ huv.2).resolve_left (by simp [u.2, v.2])
    exact (mem_ball (x := (V, A))).1 h'
  · rintro h ⟨u, v⟩ huv
    by_cases hu : u ∈ V
    · by_cases hv : v ∈ V
      · refine .inr ((mem_ball (x := (V, A)) (u := ⟨u, hu⟩) (v := ⟨v, hv⟩)).2 ?_)
        by_cases hne : (⟨u, hu⟩ : {v // v ∈ V}) = ⟨v, hv⟩
        · exact ⟨0, t.zero_le, hne⟩
        · exact h _ _ ⟨hne, huv⟩
      · exact .inl (.inr hv)
    · exact .inl (.inl hu)

/-- The test of the directed spanner: `A` spans the directed graph `(V, E)` with stretch `t`. -/
theorem spans_iff_isDirectedSpanner {V : List ℕ} {E A : List (ℕ × ℕ)} (hA : ∀ a ∈ A, a ∈ E)
    {t : ℕ} :
    spans V E A t = true ↔ IsDirectedSpanner (digraph (V, E)) (digraph (V, A)) t := by
  have hle : digraph (V, A) ≤ digraph (V, E) := fun _ _ h => ⟨h.1, hA _ h.2⟩
  rw [spans_eq_true_iff, isDirectedSpanner_iff_walk hle t.cast_nonneg]
  simp only [Nat.cast_le, and_comm]

/-! ### Undirected graphs -/

/-- Each edge of the list, as the two arcs between its ends. -/
def bothWays (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map fun e => (e.2, e.1)

/-- The arcs are the listed pairs and their reversals. -/
theorem mem_bothWays {E : List (ℕ × ℕ)} {u v : ℕ} :
    (u, v) ∈ bothWays E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [bothWays]

/-- The arcs in both directions are the adjacent pairs of the graph. -/
theorem digraph_bothWays_adj {V : List ℕ} {E : List (ℕ × ℕ)} {u v : {v // v ∈ V}} :
    (digraph (V, bothWays E)).Adj u v ↔ (graph (V, E)).Adj u v := by
  rw [graph_adj, ← mem_bothWays]
  exact and_congr_left fun _ => Subtype.ext_iff.not

/-- The directed walks of the arcs in both directions are the walks of the graph. -/
theorem hasWalk_bothWays {V : List ℕ} {E : List (ℕ × ℕ)} {k : ℕ} {u v : {v // v ∈ V}} :
    HasWalk (digraph (V, bothWays E)) k u v ↔ ∃ p : (graph (V, E)).Walk u v, p.length = k := by
  induction k generalizing u with
  | zero => exact ⟨fun h => h ▸ ⟨.nil, rfl⟩, fun ⟨p, hp⟩ => p.eq_of_length_eq_zero hp⟩
  | succ k ih =>
    constructor
    · rintro ⟨w, huw, hwv⟩
      obtain ⟨p, hp⟩ := ih.1 hwv
      exact ⟨.cons (digraph_bothWays_adj.1 huw) p, by simp [hp]⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons h p => exact ⟨_, digraph_bothWays_adj.2 h, ih.2 ⟨p, by simpa using hp⟩⟩

/-- The test of the undirected spanner: `A` spans the graph `(V, E)` with stretch `t`. -/
theorem spans_iff_isSpanner {V : List ℕ} {E A : List (ℕ × ℕ)} (hA : ∀ a ∈ A, a ∈ E) {t : ℕ} :
    spans V (bothWays E) (bothWays A) t = true ↔ IsSpanner (graph (V, E)) (graph (V, A)) t := by
  have hle : graph (V, A) ≤ graph (V, E) := fun u v h => by
    rw [graph_adj] at h ⊢
    exact ⟨h.1, h.2.imp (hA _) (hA _)⟩
  rw [spans_eq_true_iff, isSpanner_iff_walk hle]
  simp only [digraph_bothWays_adj, Nat.cast_le]
  refine forall₂_congr fun u v => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨k, hk, h⟩
    obtain ⟨p, rfl⟩ := hasWalk_bothWays.1 h
    exact ⟨p, hk⟩
  · rintro ⟨p, hp⟩
    exact ⟨_, hp, hasWalk_bothWays.2 ⟨p, rfl⟩⟩

/-- The test of connectedness: some vertex reaches every vertex. -/
def connected (V : List ℕ) (E : List (ℕ × ℕ)) : Bool :=
  V.any fun u => V.all fun v => decide (v ∈ ball V (bothWays E) u V.length)

/-- The test accepts the connected graphs, which have at least one vertex. -/
theorem connected_eq_true_iff {V : List ℕ} {E : List (ℕ × ℕ)} :
    connected V E = true ↔ (graph (V, E)).Connected := by
  have key (u v : {v // v ∈ V}) :
      v.val ∈ ball V (bothWays E) u V.length ↔ (graph (V, E)).Reachable u v := by
    constructor
    · intro h
      obtain ⟨k, -, hk⟩ := (mem_ball (x := (V, bothWays E))).1 h
      obtain ⟨p, -⟩ := hasWalk_bothWays.1 hk
      exact ⟨p⟩
    · rintro ⟨p⟩
      rw [← mem_ball_of_length_le (le_max_left V.length p.length)]
      exact (mem_ball (x := (V, bothWays E))).2 ⟨_, le_max_right _ _, hasWalk_bothWays.2 ⟨p, rfl⟩⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  simp only [connected, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Subtype.exists,
    Subtype.forall, ← key, exists_prop]

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} {enc : α ↪ List Bool}

/-- The two arcs of every edge are listed in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bothWays {E : α → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun a => bothWays (E a)) enc (encList (encProd encNat encNat)) := by
  unfold bothWays
  fun_prop

/-- A pass of the search takes polynomial time. -/
theorem computableInPolyTime_searchStep :
    ComputableInPolyTime (fun p : (List ℕ × List (ℕ × ℕ)) × List ℕ => searchStep p.1.1 p.1.2 p.2)
      (encProd (encProd (encList encNat) (encList (encProd encNat encNat))) (encList encNat))
      (encList encNat) := by
  unfold searchStep
  fun_prop

/-- The search takes polynomial time when the number of passes is written in unary: every
intermediate list is a sublist of the list of vertices. -/
@[fun_prop]
theorem computableInPolyTime_ball {V : α → List ℕ} {A : α → List (ℕ × ℕ)} {u n : α → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hA : ComputableInPolyTime A enc (encList (encProd encNat encNat)))
    (hu : ComputableInPolyTime u enc encNat) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a => ball (V a) (A a) (u a) (n a)) enc (encList encNat) :=
  ComputableInPolyTime.iterateWith (par := fun a => (V a, A a))
    (init := fun a => (V a).filter fun v => decide (v = u a))
    (step := fun p s => searchStep p.1 p.2 s) (hV.prod hA) hn (by fun_prop)
    computableInPolyTime_searchStep hV.polyBounded_length
    fun a i _ => length_encList_sublist encNat (ball_sublist (V a) (A a) (u a) i)

/-- The test of Lemma 2.1 takes polynomial time, with `t` in binary. -/
@[fun_prop]
theorem computableInPolyTime_spans {V : α → List ℕ} {E A : α → List (ℕ × ℕ)} {t : α → ℕ}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hE : ComputableInPolyTime E enc (encList (encProd encNat encNat)))
    (hA : ComputableInPolyTime A enc (encList (encProd encNat encNat)))
    (ht : ComputableInPolyTime t enc encNat) :
    ComputableInPolyTime (fun a => spans (V a) (E a) (A a) (t a)) enc encBool := by
  unfold spans
  fun_prop

/-- Connectedness is tested in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_connected {V : α → List ℕ} {E : α → List (ℕ × ℕ)}
    (hV : ComputableInPolyTime V enc (encList encNat))
    (hE : ComputableInPolyTime E enc (encList (encProd encNat encNat))) :
    ComputableInPolyTime (fun a => connected (V a) (E a)) enc encBool := by
  unfold connected
  fun_prop

end PolyTime

end Peleg1989.Verifier
