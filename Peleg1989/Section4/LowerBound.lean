module

public import Peleg1989.Section4.EdgeConnectivity

/-! # Section 4: directed graphs without sparse spanners

The complete bipartite graph with all edges directed one way, Lemma 4.1, Theorem 4.2 and
Figure 10. -/

@[expose] public section

namespace Peleg1989

/-- `D` has at most one directed path between any two nodes. A directed path is given by the list of
its nodes, which are distinct. -/
def UniquePaths {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v, ∀ p q : List V, (u :: p).IsChain D.Adj → (u :: q).IsChain D.Adj →
    (u :: p).Nodup → (u :: q).Nodup → (u :: p).getLast? = some v → (u :: q).getLast? = some v →
      p = q

/-- When `u` reaches `v`, some directed path, with distinct nodes, leads from `u` to `v`. -/
theorem exists_path_of_reaches {V : Type*} {D : Digraph V} {u v : V} (h : Reaches D u v) :
    ∃ p : List V, (u :: p).IsChain D.Adj ∧ (u :: p).Nodup ∧ (u :: p).getLast? = some v := by
  rw [reaches_iff_reflTransGen] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], by simp⟩
  | @head u x hux _ ih =>
    obtain ⟨p, hp, hnodup, hlast⟩ := ih
    by_cases hu : u ∈ x :: p
    · -- The path from `x` passes through `u`: its part from `u` on is the path.
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hu
      rw [hl] at hp hnodup hlast
      refine ⟨l₂, hp.right_of_append, (List.nodup_append.1 hnodup).2.1, ?_⟩
      rwa [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil u l₂)] at hlast
    · exact ⟨x :: p, List.isChain_cons_cons.2 ⟨hux, hp⟩, List.nodup_cons.2 ⟨hu, hnodup⟩,
        by rwa [List.getLast?_cons_cons]⟩

/-- **Section 4, graphs with unique paths** (`text:4-unique`). For the directed graphs that have at
most one directed path between any two nodes, no proper subgraph is a spanner. (The paper says "no
subgraph".) Loops are excluded: the paper defines spanners for simple graphs. -/
theorem eq_of_uniquePaths {V : Type*} {D D' : Digraph V} (hloop : ∀ u, ¬ D.Adj u u)
    (hD : UniquePaths D) {t : ℝ} (h : IsDirectedSpanner D D' t) : D' = D := by
  refine le_antisymm h.1 fun u v huv => ?_
  obtain ⟨p, hp, hnodup, hlast⟩ :=
    exists_path_of_reaches (h.2 u v ⟨1, hasWalk_one.2 huv⟩).1
  have huv' : u ≠ v := fun he => hloop v (he ▸ huv)
  obtain rfl : p = [v] := hD u v p [v] (hp.imp fun _ _ hab => h.1 hab) (by simpa using huv)
    hnodup (by simpa using huv') hlast (by simp)
  simpa using hp

/-- The complete bipartite graph `(X, Y, E)` with all edges directed from `X` to `Y`. -/
def bipartiteDigraph (X Y : Type*) : Digraph (X ⊕ Y) where
  Adj u v := u.isLeft ∧ v.isRight

/-- **Section 4, the complete bipartite graph** (`text:4-bipartite`). There are `n`-vertex,
`Ω(n²)`-edge directed graphs that have at most one directed path between any two nodes: the complete
bipartite graph with `|X| = |Y| = n / 2` has `n² / 4` edges. For such graphs no proper subgraph is a
spanner. -/
theorem bipartiteDigraph_spec (m : ℕ) :
    UniquePaths (bipartiteDigraph (Fin m) (Fin m)) ∧
      4 * (arcs (bipartiteDigraph (Fin m) (Fin m))).ncard = (Nat.card (Fin m ⊕ Fin m)) ^ 2 ∧
        ∀ (t : ℝ) D', IsDirectedSpanner (bipartiteDigraph (Fin m) (Fin m)) D' t →
          D' = bipartiteDigraph (Fin m) (Fin m) := by
  have hpaths : UniquePaths (bipartiteDigraph (Fin m) (Fin m)) := by
    -- A directed path has at most one arc, as no arc leaves `Y`.
    have hshort : ∀ (u : Fin m ⊕ Fin m) (p : List (Fin m ⊕ Fin m)),
        (u :: p).IsChain (bipartiteDigraph (Fin m) (Fin m)).Adj → p = [] ∨ ∃ x, p = [x] := by
      intro u p hp
      match p, hp with
      | [], _ => exact .inl rfl
      | [x], _ => exact .inr ⟨x, rfl⟩
      | x :: y :: l, hp =>
        simp only [List.isChain_cons_cons, bipartiteDigraph] at hp
        obtain ⟨⟨-, h₁⟩, ⟨h₂, -⟩, -⟩ := hp
        cases x <;> simp at h₁ h₂
    intro u v p q hp hq hp' hq' hpv hqv
    rcases hshort u p hp with rfl | ⟨x, rfl⟩ <;> rcases hshort u q hq with rfl | ⟨y, rfl⟩ <;>
      simp_all
  refine ⟨hpaths, ?_, fun t D' h => eq_of_uniquePaths ?_ hpaths h⟩
  · have harcs : arcs (bipartiteDigraph (Fin m) (Fin m)) =
        Set.range fun x : Fin m × Fin m => (Sum.inl x.1, Sum.inr x.2) := by
      ext ⟨u, v⟩
      rcases u with u | u <;> rcases v with v | v <;> simp [arcs, bipartiteDigraph]
    rw [harcs, Set.ncard_range_of_injective]
    · rw [Nat.card_prod, Nat.card_sum, Nat.card_fin]
      ring
    · rintro ⟨a, b⟩ ⟨c, d⟩ h
      simpa using h
  · rintro (u | u) <;> simp [bipartiteDigraph]

/-- The graph of the proof of Lemma 4.1. Its vertices are `0, …, n - 1`, arranged in a ring, and its
edges are those of `E_l = {i → (i + l t + 1) mod n}` for `0 ≤ l ≤ p`, where `p = ⌊(n - t) / t²⌋`.
Departure from the paper: for `t = 1` the edges of `E_{n-1}` are loops, which are left out. -/
def ringDigraph (n t : ℕ) : Digraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ l ≤ (n - t) / t ^ 2, j.val = (i.val + l * t + 1) % n

/-- With `p = ⌊(n - t) / t²⌋`, the distance `t + t² p` that `t` edges of `E_p` traverse is at most
`n`. -/
private theorem add_sq_mul_le {n t : ℕ} (htn : t ≤ n) : t + t ^ 2 * ((n - t) / t ^ 2) ≤ n := by
  have := Nat.mul_div_le (n - t) (t ^ 2)
  omega

/-- A sequence of `m` edges `e_j ∈ E_{l_j}` leads from `i` to `(i + m + t Σ l_j) mod n`, and
`Σ l_j ≤ m p`. -/
theorem HasWalk.ringDigraph_val {n t m : ℕ} {i j : Fin n} (h : HasWalk (ringDigraph n t) m i j) :
    ∃ L ≤ m * ((n - t) / t ^ 2), j.val = (i.val + (m + t * L)) % n := by
  induction m generalizing i with
  | zero =>
    obtain rfl : i = j := h
    exact ⟨0, by simp, by simp [Nat.mod_eq_of_lt i.isLt]⟩
  | succ m ih =>
    obtain ⟨x, ⟨-, l, hl, hx⟩, hxj⟩ := h
    obtain ⟨L, hL, hj⟩ := ih hxj
    refine ⟨l + L, by rw [Nat.succ_mul]; omega, ?_⟩
    rw [hj, hx, Nat.mod_add_mod]
    congr 1
    ring

/-- Two distances between `1` and `n` that lead from the same vertex of the ring to the same vertex
are equal. -/
private theorem eq_of_add_mod_eq {n i a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ n) (hb : 1 ≤ b) (hb' : b ≤ n)
    (h : (i + a) % n = (i + b) % n) : a = b := by
  have h' : a ≡ b [MOD n] := Nat.ModEq.add_left_cancel' i h
  exact h'.eq_of_abs_lt (by rw [abs_lt]; omega)

/-- The only `t`-spanner of the graph of the proof of Lemma 4.1 is the graph itself. An omitted edge
`i → i'` of `E_l` is replaced by a sequence of `m` edges `e_j ∈ E_{l_j}` with `2 ≤ m ≤ t`. The
sequence traverses the distance `m + t Σ l_j`, which is at least `1` and at most `t + t² p ≤ n`, and
the omitted edge traverses `l t + 1`, which is also between `1` and `n`. Both lead from `i` to `i'`,
so that `m + t Σ l_j = l t + 1`, which is impossible for `2 ≤ m ≤ t`.

Departure from the paper: the paper concludes from `t + t² p ≤ n` that the sequence cannot complete
a whole lap around the ring. When `t + t² p = n`, as for `n = 6` and `t = 2`, `t` edges of `E_p`
complete exactly one lap. The proof uses that both distances are between `1` and `n`. -/
theorem isDirectedSpanner_ringDigraph_iff {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (D' : Digraph (Fin n)) :
    IsDirectedSpanner (ringDigraph n t) D' t ↔ D' = ringDigraph n t := by
  constructor
  · intro h
    refine le_antisymm h.1 fun i i' hii' => ?_
    by_contra homit
    obtain ⟨m, hm, hmt⟩ :=
      (isDirectedSpanner_iff_walk h.1 (Nat.cast_nonneg t)).1 h i i' hii'
    replace hmt : m ≤ t := by exact_mod_cast hmt
    obtain ⟨hne, l, hl, hi'⟩ := hii'
    have hm2 : 2 ≤ m := by
      rcases m with - | - | m
      · exact absurd hm hne
      · exact absurd (hasWalk_one.1 hm) homit
      · omega
    obtain ⟨L, hL, hi''⟩ := (hm.mono h.1).ringDigraph_val
    have hlap := add_sq_mul_le htn
    set p := (n - t) / t ^ 2
    have hL' : t * L ≤ t ^ 2 * p := by
      calc t * L ≤ t * (t * p) := by gcongr; exact hL.trans (by gcongr)
        _ = t ^ 2 * p := by ring
    have hl' : l * t ≤ t ^ 2 * p := by
      calc l * t ≤ p * t := by gcongr
        _ ≤ p * (t * t) := by gcongr; exact Nat.le_mul_of_pos_left t ht
        _ = t ^ 2 * p := by ring
    have heq : m + t * L = l * t + 1 := by
      refine eq_of_add_mod_eq (n := n) (i := i) (by omega) (by omega) (by omega) (by omega) ?_
      rw [← hi'', hi', Nat.add_assoc]
    rcases Nat.lt_or_ge L l with hLl | hlL
    · have : (L + 1) * t ≤ l * t := by gcongr; exact hLl
      rw [Nat.add_mul, Nat.mul_comm L] at this
      omega
    · have : l * t ≤ L * t := by gcongr
      rw [Nat.mul_comm L] at this
      omega
  · rintro rfl
    exact (isDirectedSpanner_iff_walk le_rfl (Nat.cast_nonneg t)).2 fun u v huv =>
      ⟨1, hasWalk_one.2 huv, by exact_mod_cast ht⟩

/-- The distances `l t + 1`, for `0 ≤ l ≤ p`, that the edges of the graph of Lemma 4.1 traverse, as
elements of `ℤ / n`, without `0`. -/
def ringOffsets (n t : ℕ) [NeZero n] : Set (Fin n) :=
  {s | s ≠ 0 ∧ ∃ l ≤ (n - t) / t ^ 2, s = Fin.ofNat n (l * t + 1)}

/-- The graph of the proof of Lemma 4.1 is the directed Cayley graph of `ℤ / n` with the generators
`l t + 1`, for `0 ≤ l ≤ p`. -/
theorem ringDigraph_eq_cayleyDigraph (n t : ℕ) [NeZero n] :
    ringDigraph n t = cayleyDigraph (ringOffsets n t) := by
  ext i j
  refine and_congr (by rw [ne_eq, ne_eq, sub_eq_zero, eq_comm]) ?_
  refine exists_congr fun l => and_congr_right fun _ => ?_
  rw [sub_eq_iff_eq_add', Fin.ext_iff, Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, Nat.add_assoc]

/-- `0` is not one of the distances. -/
theorem zero_notMem_ringOffsets (n t : ℕ) [NeZero n] : (0 : Fin n) ∉ ringOffsets n t :=
  fun h => h.1 rfl

/-- The distance `1` of the edges of `E_0` generates `ℤ / n`. -/
theorem closure_ringOffsets {n : ℕ} (t : ℕ) [NeZero n] (hn : 2 ≤ n) :
    AddSubgroup.closure (ringOffsets n t) = ⊤ := by
  have h1 : (1 : Fin n) ∈ AddSubgroup.closure (ringOffsets n t) := by
    refine AddSubgroup.subset_closure ⟨?_, 0, Nat.zero_le _, ?_⟩
    · rw [ne_eq, Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt hn]
      exact one_ne_zero
    · rw [Nat.zero_mul]
      rfl
  have hk : ∀ k : ℕ, Fin.ofNat n k ∈ AddSubgroup.closure (ringOffsets n t) := by
    intro k
    induction k with
    | zero => exact zero_mem _
    | succ k ih =>
      have : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        rw [Fin.ext_iff, Fin.val_add, Fin.val_one']
        simp
      rw [this]
      exact add_mem ih h1
  refine eq_top_iff.2 fun i _ => ?_
  have := hk i.val
  rwa [Fin.ofNat_val_eq_self] at this

/-- For `t ≥ 2` the distances `l t + 1`, for `0 ≤ l ≤ p`, are distinct and between `1` and
`n - 1`. -/
theorem ncard_ringOffsets {n t : ℕ} [NeZero n] (ht : 2 ≤ t) (htn : t ≤ n) :
    (ringOffsets n t).ncard = (n - t) / t ^ 2 + 1 := by
  have hlap := add_sq_mul_le htn
  have hlt : ∀ l ≤ (n - t) / t ^ 2, l * t + 1 < n := by
    intro l hl
    have : l * t * 2 ≤ t ^ 2 * ((n - t) / t ^ 2) := by
      calc l * t * 2 ≤ (n - t) / t ^ 2 * t * t := by gcongr
        _ = t ^ 2 * ((n - t) / t ^ 2) := by ring
    omega
  have himage : ringOffsets n t =
      (fun l => Fin.ofNat n (l * t + 1)) '' (Finset.range ((n - t) / t ^ 2 + 1) : Set ℕ) := by
    ext s
    constructor
    · rintro ⟨-, l, hl, rfl⟩
      exact ⟨l, by simpa [Nat.lt_succ_iff] using hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      replace hl : l ≤ (n - t) / t ^ 2 := by simpa [Nat.lt_succ_iff] using hl
      refine ⟨?_, l, hl, rfl⟩
      rw [ne_eq, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (hlt l hl)]
      exact Nat.succ_ne_zero _
  rw [himage, Set.InjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]
  intro l hl l' hl' he
  replace hl : l ≤ (n - t) / t ^ 2 := by simpa [Nat.lt_succ_iff] using hl
  replace hl' : l' ≤ (n - t) / t ^ 2 := by simpa [Nat.lt_succ_iff] using hl'
  have he' : l * t + 1 = l' * t + 1 := by
    have := congrArg Fin.val he
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (hlt l hl),
      Nat.mod_eq_of_lt (hlt l' hl')] at this
  exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.succ_injective he')

/-- For `t = 1` the distances are the nonzero elements of `ℤ / n`. -/
theorem ncard_ringOffsets_one (n : ℕ) [NeZero n] : (ringOffsets n 1).ncard = n - 1 := by
  have h : ringOffsets n 1 = {0}ᶜ := by
    ext s
    refine ⟨fun hs => hs.1, fun hs => ⟨hs, s.val - 1, ?_, ?_⟩⟩
    · rw [one_pow, Nat.div_one]
      omega
    · have hpos : 1 ≤ s.val := Nat.one_le_iff_ne_zero.2 fun h0 => hs (Fin.ext h0)
      rw [Nat.mul_one, Nat.sub_add_cancel hpos, Fin.ofNat_val_eq_self]
  rw [h, Set.ncard_compl, Set.ncard_singleton, Nat.card_fin]

/-- The number of the distances is between `n / (2 t²)` and `n / t² + 1`. For `t ≥ 2` it is `p + 1`,
and `n - t < t² (p + 1)` with `t ≤ t² (p + 1)`. -/
theorem ncard_ringOffsets_bounds {n t : ℕ} [NeZero n] (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    (n : ℝ) / (2 * t ^ 2) ≤ (ringOffsets n t).ncard ∧
      ((ringOffsets n t).ncard : ℝ) ≤ n / t ^ 2 + 1 := by
  have htpos : (0 : ℝ) < t ^ 2 := by positivity
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · rw [ncard_ringOffsets_one, Nat.cast_sub (by omega)]
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    constructor <;> push_cast <;> linarith
  · rw [ncard_ringOffsets ht2 htn]
    have hlap := add_sq_mul_le htn
    have hlt := Nat.lt_mul_div_succ (n - t) (Nat.pow_pos (n := 2) (by omega : 0 < t))
    set p := (n - t) / t ^ 2
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have h₁ : t ≤ t ^ 2 * (p + 1) :=
        (Nat.le_self_pow two_ne_zero t).trans (Nat.le_mul_of_pos_right _ p.succ_pos)
      have h₂ : n ≤ (p + 1) * (2 * t ^ 2) := by
        calc n ≤ t ^ 2 * (p + 1) + t ^ 2 * (p + 1) := by omega
          _ = (p + 1) * (2 * t ^ 2) := by ring
      exact_mod_cast h₂
    · push_cast
      gcongr
      rw [le_div_iff₀ htpos, mul_comm]
      exact_mod_cast (Nat.le_add_left _ _).trans hlap

/-- Lemma 4.1 for the graph of its proof. For every `t ≥ 1` and `n ≥ t`, `n ≥ 2`,
the only `t`-spanner of the graph is itself; it has `Ω(n² / t²)` edges, and its directed
edge-connectivity is `Θ(n / t²)` when `n ≥ t²` (and 1 otherwise). The paper states the
edge-connectivity without an argument; the proof is that of `edgeConnectivity_cayleyDigraph`, for
the group `ℤ / n`. -/
theorem ringDigraph_spec {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    (∀ D', IsDirectedSpanner (ringDigraph n t) D' t ↔ D' = ringDigraph n t) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs (ringDigraph n t)).ncard ∧
        (n : ℝ) / (2 * t ^ 2) ≤ edgeConnectivity (ringDigraph n t) ∧
          (edgeConnectivity (ringDigraph n t) : ℝ) ≤ n / t ^ 2 + 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨hlow, hup⟩ := ncard_ringOffsets_bounds ht htn hn
  refine ⟨isDirectedSpanner_ringDigraph_iff ht htn, ?_⟩
  rw [ringDigraph_eq_cayleyDigraph, ncard_arcs_cayleyDigraph, Nat.card_fin,
    edgeConnectivity_cayleyDigraph (zero_notMem_ringOffsets n t) (closure_ringOffsets t hn)]
  refine ⟨?_, hlow, hup⟩
  rw [Nat.cast_mul, sq (n : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg n)

/-- The directed edge-connectivity of the graph of Lemma 4.1 for `t ≥ 2`: it is the number `p + 1`
of the edges that leave a vertex. -/
theorem edgeConnectivity_ringDigraph {t n : ℕ} (ht : 2 ≤ t) (htn : t ≤ n) :
    edgeConnectivity (ringDigraph n t) = (n - t) / t ^ 2 + 1 := by
  have hn : 2 ≤ n := ht.trans htn
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  rw [ringDigraph_eq_cayleyDigraph, edgeConnectivity_cayleyDigraph (zero_notMem_ringOffsets n t)
    (closure_ringOffsets t hn), ncard_ringOffsets ht htn]

/-- **Lemma 4.1** (`lem:4.1`). For every `t ≥ 1` and `n ≥ t` there exists an `n`-vertex directed
graph `G` with `Ω(n² / t²)` edges and `O(n / t²)` directed edge-connectivity for which the only
`t`-spanner is `G` itself. The edge-connectivity is at least `n / (2 t²)` and at most `n / t² + 1`.
For `n = t` the graph of the proof is a directed cycle, whose edge-connectivity is 1, so that no
constant makes it `O(n / t²)` for all `t`. For `n = 1` the only graph without loops has no edge: the
bounds need `n ≥ 2`. -/
theorem lemma4_1 {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D).ncard ∧
        (n : ℝ) / (2 * t ^ 2) ≤ edgeConnectivity D ∧
          (edgeConnectivity D : ℝ) ≤ n / t ^ 2 + 1 ∧
            ∀ D', IsDirectedSpanner D D' t ↔ D' = D := by
  obtain ⟨hspanner, harcs, hlow, hup⟩ := ringDigraph_spec ht htn hn
  exact ⟨ringDigraph n t, fun u hu => hu.1 rfl, harcs, hlow, hup, hspanner⟩

/-- **Lemma 4.1** (`lem:4.1`), with the printed bound `O(n / t²)` on the edge-connectivity, here
`2 n / t²`. For `n ≥ t²` it follows from `lemma4_1`. For `n < t² / 2` the bound is less than 1, and
leaves only graphs that are not strongly connected. For `n < t²` the graph is that of the arcs from
one vertex to all the others. -/
theorem lemma4_1_printed {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (hn : 2 ≤ n) :
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧
      (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D).ncard ∧
        (edgeConnectivity D : ℝ) ≤ 2 * (n / t ^ 2) ∧
          ∀ D', IsDirectedSpanner D D' t ↔ D' = D := by
  have ht0 : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  rcases le_or_gt (t ^ 2) n with h | h
  · obtain ⟨D, hloop, harcs, -, hup, hspanner⟩ := lemma4_1 ht htn hn
    have h1 : (1 : ℝ) ≤ n / t ^ 2 := (one_le_div ht0).2 (by exact_mod_cast h)
    exact ⟨D, hloop, harcs, by linarith, hspanner⟩
  have : NeZero n := ⟨by omega⟩
  let D : Digraph (Fin n) := ⟨fun u v => u = 0 ∧ v ≠ 0⟩
  have hnt : (Fin.mk 1 (by omega) : Fin n) ≠ 0 := by simp [Fin.ext_iff]
  refine ⟨D, fun u hu => hu.2 hu.1, ?_, ?_, fun D' => ⟨fun h' => ?_, ?_⟩⟩
  · -- There are `n - 1` arcs, and `n² / (2 t²) < n / 2`.
    have harcs : arcs D = (fun v => ((0 : Fin n), v)) '' {0}ᶜ := by
      ext ⟨u, v⟩
      simp [arcs, D, eq_comm, and_comm]
    rw [harcs, Set.ncard_image_of_injective _ (Prod.mk_right_injective _), Set.ncard_compl,
      Set.ncard_singleton, Nat.card_fin, Nat.cast_sub (by omega), Nat.cast_one,
      div_le_iff₀ (by positivity)]
    have h1 : (n : ℝ) ≤ t ^ 2 := by exact_mod_cast h.le
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · -- No arc leaves the set of the other vertices.
    have h0 := edgeConnectivity_le_ncard_arcCut D (A := {0}ᶜ) ⟨_, hnt⟩ (by simp)
    have : arcCut D {0}ᶜ = ∅ := by
      ext ⟨u, v⟩
      simp +contextual [arcCut, D]
    rw [this, Set.ncard_empty, Nat.le_zero] at h0
    rw [h0, Nat.cast_zero]
    positivity
  · -- The arc `0 → v` is the only directed path from `0` to `v`.
    refine le_antisymm h'.1 fun u v huv => ?_
    obtain ⟨k, hk⟩ := (h'.2 u v ⟨1, hasWalk_one.2 huv⟩).1
    match k, hk with
    | 0, hk => exact absurd (hk.symm.trans huv.1) huv.2
    | 1, hk => exact hasWalk_one.1 hk
    | k + 2, ⟨w, hw, x, hx, _⟩ => exact absurd (h'.1 hx).1 (h'.1 hw).2
  · rintro rfl
    exact (isDirectedSpanner_iff_walk le_rfl t.cast_nonneg).2 fun u v huv =>
      ⟨1, hasWalk_one.2 huv, by exact_mod_cast ht⟩

/-- A directed graph with positive edge-connectivity is strongly connected. -/
theorem reaches_of_edgeConnectivity_pos {V : Type*} {D : Digraph V} (h : 0 < edgeConnectivity D)
    (u v : V) : Reaches D u v := by
  by_contra huv
  refine h.ne' (Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, Set.empty_subset _, Set.ncard_empty _,
    fun hD => huv ?_⟩))
  have hD' : deleteArcs D ∅ = D := by
    ext a b
    simp [deleteArcs]
  exact hD' ▸ hD u v

/-- **Theorem 4.2** (`thm:4.2`). For every `t ≥ 1` there are infinitely many `n`-vertex directed
graphs for which every `t`-spanner requires `Ω(n² / t²)` edges: one for every `n ≥ max(t, 2)`, with
the constant `1/2`. The graphs are strongly connected; without this condition, which the paper
states only in the text before Lemma 4.1 ("high (strong) edge-connectivity"), the complete bipartite
graph of `bipartiteDigraph_spec` would do. -/
theorem theorem4_2 {t : ℕ} (ht : 1 ≤ t) : ∀ n : ℕ, t ≤ n → 2 ≤ n →
    ∃ D : Digraph (Fin n), (∀ u, ¬ D.Adj u u) ∧ (∀ u v, Reaches D u v) ∧
      ∀ D', IsDirectedSpanner D D' t → (n : ℝ) ^ 2 / (2 * t ^ 2) ≤ (arcs D').ncard := by
  intro n htn hn
  obtain ⟨D, hloop, harcs, hlow, -, hspanner⟩ := lemma4_1 ht htn hn
  have hpos : (0 : ℝ) < edgeConnectivity D :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast (by omega : 0 < n)) (by positivity)) hlow
  exact ⟨D, hloop, reaches_of_edgeConnectivity_pos (by exact_mod_cast hpos),
    fun D' hD' => (hspanner D').1 hD' ▸ harcs⟩

/-- **Figure 10** (`fig:10`). The graph `G` for `n = 7` and `t = 2`: `p = 1`, and the edges are
those of `E_0`, `i → i + 1`, and those of `E_1`, `i → i + 3`. -/
theorem figure10 : (7 - 2) / 2 ^ 2 = 1 ∧ ∀ i j : Fin 7,
    (ringDigraph 7 2).Adj i j ↔ j = i + 1 ∨ j = i + 3 := by
  refine ⟨rfl, fun i j => ?_⟩
  have h : (ringDigraph 7 2).Adj i j ↔
      i ≠ j ∧ (j.val = (i.val + 1) % 7 ∨ j.val = (i.val + 3) % 7) := by
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨l, hl, h⟩
      replace hl : l ≤ 1 := hl
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨0, Nat.zero_le _, h⟩
      · exact ⟨1, le_rfl, h⟩
  rw [h]
  clear h
  revert i j
  decide

end Peleg1989
