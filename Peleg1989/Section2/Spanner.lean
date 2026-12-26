module

public import Peleg1989.Defs

/-! # Section 2: the edge criterion for spanners

Lemma 2.1, for undirected and for directed graphs, in the forms that the constructions use. -/

@[expose] public section

namespace Peleg1989

variable {V : Type*}

/-- **Lemma 2.1** (`lem:2.1`). The subgraph `G' = (V, E')` is a `t`-spanner of the graph
`G = (V, E)` iff for every `(u, v) ∈ E`, `dist(u, v, G') ≤ t`. -/
theorem lemma2_1 {G G' : SimpleGraph V} (hG : G' ≤ G) (t : ℝ) :
    IsSpanner G G' t ↔ ∀ u v, G.Adj u v → G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t := by
  constructor
  · rintro ⟨-, h⟩ u v huv
    simpa [SimpleGraph.dist_eq_one_iff_adj.2 huv] using h u v huv.reachable
  · intro h
    -- Each edge of a walk of `G` is replaced by a path of `G'` of length at most `t`.
    have key : ∀ (u v : V) (p : G.Walk u v),
        G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t * p.length := by
      intro u v p
      induction p with
      | nil => simp
      | @cons u w v huw p ih =>
        obtain ⟨h₁, h₂⟩ := h _ _ huw
        have htri : (G'.dist u v : ℝ) ≤ G'.dist u w + G'.dist w v := by
          exact_mod_cast h₁.dist_triangle_left v
        refine ⟨h₁.trans ih.1, ?_⟩
        rw [SimpleGraph.Walk.length_cons]
        push_cast
        linarith [ih.2]
    refine ⟨hG, fun u v huv => ?_⟩
    obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
    simpa [hp] using key u v p

/-- For a connected graph `G`, a `t`-spanner is a connected subgraph `G' = (V, E')` such that
`dist(u, v, G') / dist(u, v, G) ≤ t` for all `u, v ∈ V`, as the paper defines it. -/
theorem isSpanner_iff_of_connected {G G' : SimpleGraph V} (hG : G.Connected) (t : ℝ) :
    IsSpanner G G' t ↔ G' ≤ G ∧ G'.Connected ∧
      ∀ u v, u ≠ v → (G'.dist u v : ℝ) / G.dist u v ≤ t := by
  have hpos : ∀ u v, u ≠ v → (0 : ℝ) < G.dist u v := fun u v huv => by
    exact_mod_cast (hG u v).pos_dist_of_ne huv
  constructor
  · rintro ⟨hle, h⟩
    have := hG.nonempty
    exact ⟨hle, ⟨fun u v => (h u v (hG u v)).1⟩,
      fun u v huv => (div_le_iff₀ (hpos u v huv)).2 (h u v (hG u v)).2⟩
  · rintro ⟨hle, hconn, h⟩
    refine ⟨hle, fun u v _ => ⟨hconn u v, ?_⟩⟩
    rcases eq_or_ne u v with rfl | huv
    · simp
    · exact (div_le_iff₀ (hpos u v huv)).1 (h u v huv)

/-- Lemma 2.1 with walks: `G'` is a `t`-spanner of `G` iff the endpoints of every edge of `G` are
joined by a walk of `G'` of length at most `t`. -/
theorem isSpanner_iff_walk {G G' : SimpleGraph V} (hG : G' ≤ G) (t : ℝ) :
    IsSpanner G G' t ↔ ∀ u v, G.Adj u v → ∃ p : G'.Walk u v, (p.length : ℝ) ≤ t := by
  rw [lemma2_1 hG]
  refine forall₂_congr fun u v => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hr, h⟩
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    exact ⟨p, by rwa [hp]⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.reachable, le_trans (by exact_mod_cast SimpleGraph.dist_le p) hp⟩

/-- A graph is its own `t`-spanner for every `t ≥ 1`. -/
theorem isSpanner_self (G : SimpleGraph V) {t : ℝ} (ht : 1 ≤ t) : IsSpanner G G t :=
  (isSpanner_iff_walk le_rfl t).2 fun _ _ h => ⟨h.toWalk, by simpa using ht⟩

/-- A `t`-spanner is a `t'`-spanner for every `t' ≥ t`. -/
theorem IsSpanner.mono {G G' : SimpleGraph V} {t t' : ℝ} (h : IsSpanner G G' t) (ht : t ≤ t') :
    IsSpanner G G' t' :=
  ⟨h.1, fun u v huv => ⟨(h.2 u v huv).1,
    (h.2 u v huv).2.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))⟩⟩

/-- Isomorphic graphs have the same spanners, up to the isomorphism. -/
theorem IsSpanner.of_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {G' : SimpleGraph V} {t : ℝ} (h : IsSpanner G G' t) :
    IsSpanner H (G'.map e.toEquiv.toEmbedding) t := by
  let e' : G' ≃g G'.map e.toEquiv.toEmbedding := SimpleGraph.Iso.map e.toEquiv G'
  refine ⟨?_, fun u v huv => ?_⟩
  · rw [SimpleGraph.map_le_iff_le_comap]
    intro u v huv
    exact e.map_adj_iff.2 (h.1 huv)
  · obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨h₁, h₂⟩ := h.2 u v (e.reachable_iff.1 huv)
    refine ⟨(e'.reachable_iff (u := u) (v := v)).2 h₁, ?_⟩
    have h₃ : (G'.map e.toEquiv.toEmbedding).dist (e u) (e v) = G'.dist u v := e'.dist_eq u v
    rw [h₃, e.dist_eq]
    exact h₂

/-! ### Directed graphs -/

/-- The directed walks of one arc are the arcs. -/
theorem hasWalk_one {D : Digraph V} {u v : V} : HasWalk D 1 u v ↔ D.Adj u v := by
  simp [HasWalk]

/-- Two directed walks, the second from the end of the first, make a directed walk. -/
theorem HasWalk.append {D : Digraph V} {m n : ℕ} {u v w : V} (h : HasWalk D m u v)
    (h' : HasWalk D n v w) : HasWalk D (m + n) u w := by
  induction m generalizing u with
  | zero =>
    obtain rfl : u = v := h
    simpa using h'
  | succ m ih =>
    obtain ⟨x, hux, hxv⟩ := h
    rw [Nat.add_right_comm]
    exact ⟨x, hux, ih hxv⟩

/-- A directed walk of a subgraph is a directed walk of the graph. -/
theorem HasWalk.mono {D D' : Digraph V} (hD : D ≤ D') {n : ℕ} {u v : V} (h : HasWalk D n u v) :
    HasWalk D' n u v := by
  induction n generalizing u with
  | zero => exact h
  | succ n ih =>
    obtain ⟨x, hux, hxv⟩ := h
    exact ⟨x, hD hux, ih hxv⟩

/-- The distance is attained by a walk. -/
theorem hasWalk_ddist {D : Digraph V} {u v : V} (h : Reaches D u v) :
    HasWalk D (ddist D u v) u v :=
  Nat.sInf_mem (s := {n | HasWalk D n u v}) h

/-- The distance is at most the length of every directed walk. -/
theorem ddist_le {D : Digraph V} {n : ℕ} {u v : V} (h : HasWalk D n u v) : ddist D u v ≤ n :=
  Nat.sInf_le h

/-- A vertex reaches the vertices that are related to it by the reflexive and transitive closure of
the adjacency relation. -/
theorem reaches_iff_reflTransGen {D : Digraph V} {u v : V} :
    Reaches D u v ↔ Relation.ReflTransGen D.Adj u v := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing u with
    | zero =>
      obtain rfl : u = v := h
      exact .refl
    | succ n ih =>
      obtain ⟨x, hux, hxv⟩ := h
      exact .head hux (ih hxv)
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hxy ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hn.append (hasWalk_one.2 hxy)⟩

/-- **Lemma 2.1** for directed graphs. -/
theorem lemma2_1_directed {D D' : Digraph V} (hD : D' ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    IsDirectedSpanner D D' t ↔
      ∀ u v, D.Adj u v → Reaches D' u v ∧ (ddist D' u v : ℝ) ≤ t := by
  constructor
  · rintro ⟨-, h⟩ u v huv
    obtain ⟨h₁, h₂⟩ := h u v ⟨1, hasWalk_one.2 huv⟩
    have h₃ : (ddist D u v : ℝ) ≤ 1 := by exact_mod_cast ddist_le (hasWalk_one.2 huv)
    exact ⟨h₁, h₂.trans (by simpa using mul_le_mul_of_nonneg_left h₃ ht)⟩
  · intro h
    -- Each arc of a directed walk of `D` is replaced by a directed walk of `D'`.
    have key : ∀ (n : ℕ) (u v : V), HasWalk D n u v →
        ∃ m, HasWalk D' m u v ∧ (m : ℝ) ≤ t * n := by
      intro n
      induction n with
      | zero => exact fun u v huv => ⟨0, huv, by simp⟩
      | succ n ih =>
        rintro u v ⟨x, hux, hxv⟩
        obtain ⟨h₁, h₂⟩ := h u x hux
        obtain ⟨m, hm, hmt⟩ := ih x v hxv
        refine ⟨_, (hasWalk_ddist h₁).append hm, ?_⟩
        push_cast
        linarith
    refine ⟨hD, fun u v huv => ?_⟩
    obtain ⟨m, hm, hmt⟩ := key _ u v (hasWalk_ddist huv)
    exact ⟨⟨m, hm⟩, le_trans (by exact_mod_cast ddist_le hm) hmt⟩

/-- Lemma 2.1 for directed graphs, with walks. -/
theorem isDirectedSpanner_iff_walk {D D' : Digraph V} (hD : D' ≤ D) {t : ℝ} (ht : 0 ≤ t) :
    IsDirectedSpanner D D' t ↔ ∀ u v, D.Adj u v → ∃ n, HasWalk D' n u v ∧ (n : ℝ) ≤ t := by
  rw [lemma2_1_directed hD ht]
  refine forall₂_congr fun u v => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hr, h⟩
    exact ⟨_, hasWalk_ddist hr, h⟩
  · rintro ⟨n, hn, hnt⟩
    exact ⟨⟨n, hn⟩, le_trans (by exact_mod_cast ddist_le hn) hnt⟩

end Peleg1989
