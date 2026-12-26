module

public import CslibFrontier.Foundations.Data.List.EraseDups
public import Peleg1989.Section2.Algorithm.Ball

/-! # The clusters of the algorithm

The algorithm carves the clusters out of the graph one after another
(`Peleg1989.BallGrowing.IsCarving`), until no vertex remains
(`Peleg1989.BallGrowing.isCarving_clusters`, `Peleg1989.BallGrowing.exists_mem_clusters`). So the
clusters partition the vertices. When the test of the growth is `|B_{j+1}| ≤ k |B_j|`, there are at
most `(k - 1) n` pairs of neighboring clusters
(`Peleg1989.BallGrowing.length_neighborPairs_le`): such a pair is charged to the cluster `C` that
was constructed first, and to a vertex of the other cluster that has a neighbor in `C` and that
remained when `C` was constructed. -/

@[expose] public section

namespace Peleg1989.BallGrowing

variable {E : List (ℕ × ℕ)} {R X : List ℕ} {stop : ℕ → ℕ → Bool}
  {C D : ℕ × List (ℕ × ℕ)} {L : List (ℕ × List (ℕ × ℕ))}

/-- The cluster `C`, with its center `C.1`, is the ball around the center at which the growth stops,
in the graph of the vertices of `R`. -/
def IsCluster (E : List (ℕ × ℕ)) (stop : ℕ → ℕ → Bool) (R : List ℕ) (C : ℕ × List (ℕ × ℕ)) :
    Prop :=
  C.1 ∈ R ∧ ∃ j, C.2 = ball E R C.1 j ∧
    stop (ball E R C.1 (j + 1)).length (ball E R C.1 j).length = true ∧
    ∀ i < j, stop (ball E R C.1 (i + 1)).length (ball E R C.1 i).length = false

/-- The clusters of the list are constructed one after another, each in the graph of the vertices of
`R` outside the clusters before it. -/
def IsCarving (E : List (ℕ × ℕ)) (stop : ℕ → ℕ → Bool) :
    List ℕ → List (ℕ × List (ℕ × ℕ)) → Prop
  | _, [] => True
  | R, C :: L => IsCluster E stop R C ∧ IsCarving E stop (remaining R [C]) L

/-- The vertices that remain are those of `X` outside all clusters. -/
theorem mem_remaining {v : ℕ} : v ∈ remaining X L ↔ v ∈ X ∧ ∀ C ∈ L, v ∉ verts C.2 := by
  simp [remaining]

/-- All vertices remain when there is no cluster. -/
@[simp]
theorem remaining_nil : remaining X [] = X := by simp [remaining]

/-- The vertices outside the clusters of two lists remain in two steps. -/
theorem remaining_append (L L' : List (ℕ × List (ℕ × ℕ))) :
    remaining X (L ++ L') = remaining (remaining X L) L' := by
  simp only [remaining, List.filter_filter, List.any_append, Bool.not_or]
  exact List.filter_congr fun v _ => Bool.and_comm _ _

/-- No vertex is repeated among those that remain. -/
theorem nodup_remaining (hR : R.Nodup) : (remaining R L).Nodup := hR.filter _

/-- A cluster of the graph of the vertices that remain is added at the end of a carving. -/
theorem isCarving_concat (hL : IsCarving E stop R L) (hC : IsCluster E stop (remaining R L) C) :
    IsCarving E stop R (L ++ [C]) := by
  induction L generalizing R with
  | nil => exact ⟨by simpa using hC, trivial⟩
  | cons D L ih =>
    refine ⟨hL.1, ih hL.2 ?_⟩
    rwa [← remaining_append]

/-! ### One cluster -/

/-- A cluster contains its center. -/
theorem IsCluster.center_mem (h : IsCluster E stop R C) : C.1 ∈ verts C.2 := by
  obtain ⟨-, j, h, -⟩ := h
  rw [h]
  exact center_mem_ball

/-- The vertices of a cluster are vertices of the graph that it is carved out of. -/
theorem IsCluster.subset (h : IsCluster E stop R C) : verts C.2 ⊆ R := by
  obtain ⟨hc, j, h, -⟩ := h
  rw [h]
  exact verts_ball_subset hc

/-- No vertex is repeated in a cluster. -/
theorem IsCluster.nodup (hR : R.Nodup) (h : IsCluster E stop R C) : (verts C.2).Nodup := by
  obtain ⟨-, j, h, -⟩ := h
  rw [h]
  exact nodup_verts_ball hR

/-- When the test is `|B_{j+1}| ≤ k |B_j|`, at most `(k - 1) |C|` vertices that remain after the
construction of the cluster `C` have a neighbor in `C`. -/
theorem IsCluster.length_boundary_le {k : ℝ} (hk : IsRatioTest stop k)
    (h : IsCluster E stop R C) :
    ((boundary E R C.2).length : ℝ) ≤ (k - 1) * C.2.length := by
  obtain ⟨-, j, h, hj, -⟩ := h
  rw [hk, ball_succ, length_nextBall, ← h] at hj
  push_cast at hj
  linarith

/-- Each vertex of `R` is in the cluster or remains after it, and not both. -/
theorem IsCluster.length_add_length_remaining (hR : R.Nodup) (h : IsCluster E stop R C) :
    C.2.length + (remaining R [C]).length = R.length := by
  have hperm : (verts C.2 ++ remaining R [C]).Perm R := by
    refine (List.perm_ext_iff_of_nodup ?_ hR).2 fun v => ?_
    · exact (h.nodup hR).append (nodup_remaining hR) fun v hv hv' =>
        (mem_remaining.1 hv').2 C (by simp) hv
    · rw [List.mem_append, mem_remaining]
      have : v ∈ verts C.2 → v ∈ R := fun hv => h.subset hv
      simp only [List.mem_singleton, forall_eq]
      tauto
  rw [← hperm.length_eq, List.length_append, length_verts]

/-! ### All clusters -/

/-- Each cluster of a carving is a cluster of the graph of some of the vertices. -/
theorem IsCarving.exists_isCluster (hL : IsCarving E stop R L) (hC : C ∈ L) :
    ∃ R', (∀ v ∈ R', v ∈ R) ∧ (R.Nodup → R'.Nodup) ∧ IsCluster E stop R' C := by
  induction L generalizing R with
  | nil => simp at hC
  | cons D L ih =>
    obtain rfl | hC := List.mem_cons.1 hC
    · exact ⟨R, fun _ h => h, id, hL.1⟩
    · obtain ⟨R', h₁, h₂, h₃⟩ := ih hL.2 hC
      exact ⟨R', fun v hv => (mem_remaining.1 (h₁ v hv)).1, fun hR => h₂ (nodup_remaining hR), h₃⟩

/-- The vertices of the clusters of a carving are in `R`. -/
theorem IsCarving.subset (hL : IsCarving E stop R L) (hC : C ∈ L) : verts C.2 ⊆ R := by
  obtain ⟨R', h, -, hC⟩ := hL.exists_isCluster hC
  exact fun v hv => h v (hC.subset hv)

/-- Two clusters of a carving with a common vertex are equal. -/
theorem IsCarving.eq_of_mem (hL : IsCarving E stop R L) (hC : C ∈ L) (hD : D ∈ L) {v : ℕ}
    (h : v ∈ verts C.2) (h' : v ∈ verts D.2) : C = D := by
  induction L generalizing R with
  | nil => simp at hC
  | cons A L ih =>
    obtain hCA | hC := List.mem_cons.1 hC <;> obtain hDA | hD := List.mem_cons.1 hD
    · rw [hCA, hDA]
    · exact absurd h ((mem_remaining.1 (hL.2.subset hD h')).2 C (by simp [hCA]))
    · exact absurd h' ((mem_remaining.1 (hL.2.subset hC h)).2 D (by simp [hDA]))
    · exact ih hL.2 hC hD

/-- Each cluster of a carving contains its center. -/
theorem IsCarving.center_mem (hL : IsCarving E stop R L) (hC : C ∈ L) : C.1 ∈ verts C.2 :=
  let ⟨_, _, _, h⟩ := hL.exists_isCluster hC
  h.center_mem

/-- Two clusters of a carving with the same center are equal. -/
theorem IsCarving.eq_of_center_eq (hL : IsCarving E stop R L) (hC : C ∈ L) (hD : D ∈ L)
    (h : C.1 = D.1) : C = D :=
  hL.eq_of_mem hC hD (hL.center_mem hC) (h ▸ hL.center_mem hD)

/-- The clusters have at most as many vertices in all as the graph. -/
theorem IsCarving.sum_length_le (hR : R.Nodup) (hL : IsCarving E stop R L) :
    (L.map fun C => C.2.length).sum ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons C L ih =>
    rw [List.map_cons, List.sum_cons, ← hL.1.length_add_length_remaining hR]
    exact Nat.add_le_add_left (ih (nodup_remaining hR) hL.2) _

/-! ### The number of pairs of neighboring clusters -/

/-- The clusters `C` and `D` are neighbors: an edge joins them. -/
def neighbors (E : List (ℕ × ℕ)) (C D : ℕ × List (ℕ × ℕ)) : Bool := E.any (joins C.2 D.2)

/-- An edge that joins `B` and `B'` joins `B'` and `B`. -/
theorem joins_comm (B B' : List (ℕ × ℕ)) (e : ℕ × ℕ) : joins B B' e = joins B' B e := by
  rw [Bool.eq_iff_iff]
  simp only [joins, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

/-- The relation between neighboring clusters is symmetric. -/
theorem neighbors_comm (E : List (ℕ × ℕ)) (C D : ℕ × List (ℕ × ℕ)) :
    neighbors E C D = neighbors E D C := by
  rw [neighbors, neighbors, funext (joins_comm C.2 D.2)]

/-- Two clusters are neighbors when the list of edges has the pair of a vertex of one and a vertex
of the other, in either order. -/
theorem neighbors_iff : neighbors E C D = true ↔
    ∃ u ∈ verts C.2, ∃ v ∈ verts D.2, (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [neighbors, joins, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨a, b, he, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨a, ha, b, hb, Or.inl he⟩
    · exact ⟨b, ha, a, hb, Or.inr he⟩
  · rintro ⟨u, hu, v, hv, he | he⟩
    · exact ⟨u, v, he, Or.inl ⟨hu, hv⟩⟩
    · exact ⟨v, u, he, Or.inr ⟨hu, hv⟩⟩

/-- The listed pairs are those of neighboring clusters, the one with the smaller center first. -/
theorem mem_neighborPairs {p : (ℕ × List (ℕ × ℕ)) × (ℕ × List (ℕ × ℕ))} :
    p ∈ neighborPairs E L ↔
      p.1 ∈ L ∧ p.2 ∈ L ∧ p.1.1 < p.2.1 ∧ neighbors E p.1 p.2 = true := by
  obtain ⟨C, D⟩ := p
  simp only [neighborPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq, neighbors]
  constructor
  · rintro ⟨C, hC, D, ⟨hD, h⟩, rfl, rfl⟩
    exact ⟨hC, hD, h⟩
  · rintro ⟨hC, hD, h⟩
    exact ⟨C, hC, D, ⟨hD, h⟩, rfl, rfl⟩

/-- The number of pairs of neighboring clusters of the list, each pair charged to the cluster that
comes first in the list. -/
def pairCount (E : List (ℕ × ℕ)) : List (ℕ × List (ℕ × ℕ)) → ℕ
  | [] => 0
  | C :: L => L.countP (neighbors E C) + pairCount E L

/-- The pairs `(b, b')` in relation `q`, with `b` in `l` and `b'` in `a :: l'`: those with
`b' = a`, and those with `b'` in `l'`. -/
theorem sum_map_countP_cons {α : Type*} (q : α → α → Bool) (a : α) (l l' : List α) :
    (l.map fun b => (a :: l').countP (q b)).sum =
      (l.countP fun b => q b a) + (l.map fun b => l'.countP (q b)).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.countP_cons,
      List.countP_cons]
    omega

/-- The list of the pairs of neighboring clusters is not longer than the number of these pairs,
counted at the cluster that comes first in the list. -/
theorem length_neighborPairs_le_pairCount (E : List (ℕ × ℕ)) (L : List (ℕ × List (ℕ × ℕ))) :
    (neighborPairs E L).length ≤ pairCount E L := by
  have hlen : ∀ L' : List (ℕ × List (ℕ × ℕ)), (neighborPairs E L').length =
      (L'.map fun C => L'.countP fun D => decide (C.1 < D.1) && neighbors E C D).sum := fun L' => by
    simp only [neighborPairs, List.length_flatMap, List.length_map, List.countP_eq_length_filter]
    rfl
  have hor : ∀ (L' : List (ℕ × List (ℕ × ℕ))) (C : ℕ × List (ℕ × ℕ)),
      (L'.countP fun D => decide (C.1 < D.1) && neighbors E C D) +
        (L'.countP fun D => decide (D.1 < C.1) && neighbors E D C) ≤
      L'.countP (neighbors E C) := fun L' C => by
    induction L' with
    | nil => simp
    | cons D L' ih =>
      simp only [List.countP_cons, neighbors_comm E D C]
      by_cases h₁ : C.1 < D.1
      · have h₂ : ¬ D.1 < C.1 := h₁.asymm
        simp only [h₁, h₂, decide_true, decide_false, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ite_false]
        omega
      · simp only [h₁, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
        by_cases h₂ : D.1 < C.1
        · simp only [h₂, decide_true, Bool.true_and]
          omega
        · simp only [h₂, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
          omega
  rw [hlen]
  induction L with
  | nil => simp [pairCount]
  | cons C L ih =>
    rw [List.map_cons, List.sum_cons, sum_map_countP_cons
      (fun D A : ℕ × List (ℕ × ℕ) => decide (D.1 < A.1) && neighbors E D A), pairCount,
      List.countP_cons]
    have := hor L C
    simp only [lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]
    omega

/-- At most `|S|` clusters of a carving have a vertex in the list `S`. -/
theorem IsCarving.countP_le (hL : IsCarving E stop R L) {q : ℕ × List (ℕ × ℕ) → Bool}
    (S : List ℕ) (h : ∀ D ∈ L, q D = true → ∃ v ∈ verts D.2, v ∈ S) : L.countP q ≤ S.length := by
  induction L generalizing R S with
  | nil => simp
  | cons C L ih =>
    rw [List.countP_cons]
    split_ifs with hq
    · obtain ⟨v, hv, hvS⟩ := h C (by simp) hq
      have h₁ := ih hL.2 (S.erase v) fun D hD hqD => by
        obtain ⟨w, hw, hwS⟩ := h D (by simp [hD]) hqD
        refine ⟨w, hw, (List.mem_erase_of_ne ?_).2 hwS⟩
        rintro rfl
        exact (mem_remaining.1 (hL.2.subset hD hw)).2 C (by simp) hv
      have h₂ := List.length_erase_of_mem hvS
      have h₃ := List.length_pos_of_mem hvS
      omega
    · exact ih hL.2 S fun D hD => h D (by simp [hD])

/-- The charging argument: when the test of the growth is `|B_{j+1}| ≤ k |B_j|`, there are at most
`(k - 1) n` pairs of neighboring clusters. -/
theorem IsCarving.pairCount_le {k : ℝ} (hk : IsRatioTest stop k) (hk₁ : 1 ≤ k) (hR : R.Nodup)
    (hL : IsCarving E stop R L) : (pairCount E L : ℝ) ≤ (k - 1) * R.length := by
  suffices h : (pairCount E L : ℝ) ≤ (k - 1) * (L.map fun C => C.2.length).sum from
    h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hL.sum_length_le hR)
      (sub_nonneg.2 hk₁))
  clear hR
  induction L generalizing R with
  | nil => simp [pairCount]
  | cons C L ih =>
    have h₁ : L.countP (neighbors E C) ≤ (boundary E R C.2).length :=
      hL.2.countP_le _ fun D hD h => by
        obtain ⟨u, hu, v, hv, he⟩ := neighbors_iff.1 h
        have hvR := mem_remaining.1 (hL.2.subset hD hv)
        have hvC := hvR.2 C (by simp)
        refine ⟨v, hv, mem_boundary.2 ⟨hvR.1, hvC, u, hu, adj_iff.2 ⟨?_, he.symm⟩⟩⟩
        rintro rfl
        exact hvC hu
    have h₂ : (L.countP (neighbors E C) : ℝ) ≤ (k - 1) * C.2.length :=
      le_trans (by exact_mod_cast h₁) (hL.1.length_boundary_le hk)
    have h₃ := ih hL.2
    rw [pairCount, List.map_cons, List.sum_cons]
    push_cast at h₃ ⊢
    linarith

/-! ### The clusters of a graph -/

/-- A vertex that remains after one more cluster remains before it. -/
theorem mem_remaining_append {v : ℕ} (h : v ∈ remaining X (L ++ [C])) : v ∈ remaining X L :=
  mem_remaining.2 ⟨(mem_remaining.1 h).1, fun D hD =>
    (mem_remaining.1 h).2 D (List.mem_append_left _ hD)⟩

/-- The steps of the partition for the vertices of a list `l` extend a carving to a carving, after
which no vertex of `l` remains. -/
theorem isCarving_foldl (hX : X.Nodup) (hstop : ∀ m, stop m m = true) (l : List ℕ)
    (hL : IsCarving E stop X L) :
    IsCarving E stop X (l.foldl (addCluster E X stop) L) ∧
      ∀ v ∈ remaining X (l.foldl (addCluster E X stop) L), v ∈ remaining X L ∧ v ∉ l := by
  induction l generalizing L with
  | nil => exact ⟨hL, by simp⟩
  | cons c l ih =>
    rw [List.foldl_cons]
    by_cases hc : c ∈ remaining X L
    · have hC : IsCluster E stop (remaining X L) (c, grow E (remaining X L) stop c) :=
        ⟨hc, exists_grow_eq_ball (nodup_remaining hX) hc hstop⟩
      have hadd : addCluster E X stop L c = L ++ [(c, grow E (remaining X L) stop c)] :=
        ite_eq_left hc
      rw [hadd]
      obtain ⟨h₁, h₂⟩ := ih (isCarving_concat hL hC)
      refine ⟨h₁, fun v hv => ?_⟩
      obtain ⟨h₃, h₄⟩ := h₂ v hv
      refine ⟨mem_remaining_append h₃, List.not_mem_cons_of_ne_of_not_mem ?_ h₄⟩
      rintro rfl
      exact (mem_remaining.1 h₃).2 _ (by simp) hC.center_mem
    · have hadd : addCluster E X stop L c = L := ite_eq_right hc
      rw [hadd]
      obtain ⟨h₁, h₂⟩ := ih hL
      refine ⟨h₁, fun v hv => ?_⟩
      obtain ⟨h₃, h₄⟩ := h₂ v hv
      refine ⟨h₃, List.not_mem_cons_of_ne_of_not_mem ?_ h₄⟩
      rintro rfl
      exact hc h₃

/-- The clusters of the graph `x` are carved out of it one after another. -/
theorem isCarving_clusters (x : GraphData) (hstop : ∀ m, stop m m = true) :
    IsCarving x.2 stop x.1.eraseDups (clusters x stop) :=
  (isCarving_foldl (E := x.2) (X := x.1.eraseDups) (L := []) (List.nodup_eraseDups _) hstop _
    trivial).1

/-- Every vertex is in a cluster. -/
theorem exists_mem_clusters (x : GraphData) (hstop : ∀ m, stop m m = true) {v : ℕ}
    (hv : v ∈ x.1) : ∃ C ∈ clusters x stop, v ∈ verts C.2 := by
  by_contra! h
  have hv' : v ∈ x.1.eraseDups := List.mem_eraseDups.2 hv
  exact ((isCarving_foldl (E := x.2) (X := x.1.eraseDups) (L := [])
    (List.nodup_eraseDups _) hstop _ trivial).2 v (mem_remaining.2 ⟨hv', h⟩)).2 hv'

/-- The list without repetitions is as long as the number of vertices. -/
theorem length_eraseDups_eq_natCard (X : List ℕ) :
    X.eraseDups.length = Nat.card {v // v ∈ X} := by
  rw [List.length_eraseDups]
  exact (Nat.subtype_card _ fun _ => List.mem_toFinset).symm

end Peleg1989.BallGrowing
