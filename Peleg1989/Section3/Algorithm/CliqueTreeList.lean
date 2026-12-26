module

public import Mathlib.Data.List.GetD
public import Peleg1989.Basic.Chordal.Simplicial
public import Peleg1989.Section3.Algorithm.Construction

/-! # Section 3: the list built by the algorithm is a clique tree

`IsListTree R S L` says that the list `L` of nodes is a rooted clique tree of the graph with the
vertices `S` and the adjacency `R`: its cliques are the maximal cliques, and the vertices that a
clique has in common with the cliques before it are in the clique of its parent. Adding a vertex
whose neighbors form a clique keeps this property, and Dirac's theorem gives an order of the
vertices of a chordal graph in which every vertex is added in this way. -/

@[expose] public section

namespace Peleg1989.ListConstruction

/-! ### The tests -/

/-- `adjB` decides adjacency. -/
theorem adjB_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    adjB E u v = true ↔ u ≠ v ∧ ((u, v) ∈ E ∨ (v, u) ∈ E) := by
  simp [adjB]

/-- `adjB` is symmetric. -/
theorem adjB_comm (E : List (ℕ × ℕ)) (u v : ℕ) : adjB E u v = adjB E v u := by
  rw [Bool.eq_iff_iff, adjB_iff, adjB_iff, ne_comm, or_comm]

/-- `adjB` decides adjacency in the graph with the vertices `X` and the edges `E`. -/
theorem graph_adj_iff_adjB {X : List ℕ} {E : List (ℕ × ℕ)} {u v : {v // v ∈ X}} :
    (graph (X, E)).Adj u v ↔ adjB E u.1 v.1 = true := by
  rw [graph_adj, adjB_iff]

/-- `subsetB` decides inclusion. -/
theorem subsetB_iff {A B : List ℕ} : subsetB A B = true ↔ ∀ a ∈ A, a ∈ B := by
  simp [subsetB]

/-- `meetsB` decides whether two lists have a common element. -/
theorem meetsB_iff {A B : List ℕ} : meetsB A B = true ↔ ∃ a ∈ A, a ∈ B := by
  simp [meetsB]

/-- `simplicialB` decides whether the neighbors of a vertex form a clique. -/
theorem simplicialB_iff {E : List (ℕ × ℕ)} {S : List ℕ} {v : ℕ} :
    simplicialB E S v = true ↔ ∀ a ∈ S, ∀ b ∈ S, adjB E v a = true → adjB E v b = true → a ≠ b →
      adjB E a b = true := by
  simp only [simplicialB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_true_eq]
  refine forall₂_congr fun a _ => forall₂_congr fun b _ => ?_
  cases adjB E v a <;> cases adjB E v b <;> simp [or_iff_not_imp_left]

/-! ### The invariant -/

/-- `L` is a rooted clique tree of the graph with the vertices `S` and the adjacency `R`. -/
structure IsListTree (R : ℕ → ℕ → Prop) (S : Set ℕ) (L : List Node) : Prop where
  subset : ∀ i, ∀ u ∈ clique L i, u ∈ S
  isClique : ∀ i, ∀ u ∈ clique L i, ∀ v ∈ clique L i, u ≠ v → R u v
  /-- Every clique of the graph is contained in the clique of a node. -/
  cover : ∀ Q ⊆ S, (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → R u v) → S.Nonempty →
    ∃ i < L.length, ∀ u ∈ Q, u ∈ clique L i
  antichain : ∀ i < L.length, ∀ j < L.length, (∀ u ∈ clique L i, u ∈ clique L j) → i = j
  path_zero : path L 0 = []
  /-- Every node but the first has a parent `j` before it, and what its clique has in common with
  the clique of any node before it is in the clique of `j`. -/
  parent : ∀ i < L.length, 0 < i → ∃ j < i, path L i = path L j ++ [j] ∧
    ∀ k < i, ∀ u ∈ clique L i, u ∈ clique L k → u ∈ clique L j

/-- The empty list is the clique tree of the graph without vertices. -/
theorem isListTree_nil (R : ℕ → ℕ → Prop) : IsListTree R ∅ [] :=
  ⟨by simp [clique], by simp [clique], fun _ _ _ h => absurd h Set.not_nonempty_empty, by simp,
    by simp [path], by simp⟩

/-- The cliques after the clique of the node `j` is replaced. -/
theorem clique_set {L : List Node} {j : ℕ} (hj : j < L.length) (p c : List ℕ) (i : ℕ) :
    clique (L.set j (p, c)) i = if i = j then c else clique L i := by
  simp only [clique, List.getD_eq_getElem?_getD, List.getElem?_set, hj]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- Replacing the clique of a node keeps the paths. -/
theorem path_set {L : List Node} {j : ℕ} (hj : j < L.length) (c : List ℕ) (i : ℕ) :
    path (L.set j (path L j, c)) i = path L i := by
  simp only [path, List.getD_eq_getElem?_getD, List.getElem?_set, hj]
  by_cases h : i = j
  · simp [h]
  · simp [Ne.symm h]

/-- A new node at the end keeps the cliques of the other nodes. -/
theorem clique_append_of_lt {L : List Node} {i : ℕ} (hi : i < L.length) (n : Node) :
    clique (L ++ [n]) i = clique L i := by
  simp only [clique, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- A new node at the end keeps the paths of the other nodes. -/
theorem path_append_of_lt {L : List Node} {i : ℕ} (hi : i < L.length) (n : Node) :
    path (L ++ [n]) i = path L i := by
  simp only [path, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The clique of a new node at the end. -/
theorem clique_append_self (L : List Node) (n : Node) : clique (L ++ [n]) L.length = n.2 := by
  simp [clique, List.getD_eq_getElem?_getD]

/-- The path of a new node at the end. -/
theorem path_append_self (L : List Node) (n : Node) : path (L ++ [n]) L.length = n.1 := by
  simp [path, List.getD_eq_getElem?_getD]

/-- There is no vertex in `clique L i` when the list has no node `i`. -/
theorem clique_eq_nil {L : List Node} {i : ℕ} (hi : L.length ≤ i) : clique L i = [] := by
  rw [clique, List.getD_eq_default _ _ hi]

/-- A number `i` with a vertex in `clique L i` is that of a node. -/
theorem lt_length_of_mem_clique {L : List Node} {i u : ℕ} (h : u ∈ clique L i) : i < L.length := by
  by_contra hi
  simp [clique_eq_nil (not_lt.1 hi)] at h

/-- The node `host N L` exists as soon as some clique contains `N`. -/
theorem host_spec {N : List ℕ} {L : List Node} (h : ∃ i < L.length, ∀ u ∈ N, u ∈ clique L i) :
    host N L < L.length ∧ ∀ u ∈ N, u ∈ clique L (host N L) := by
  rw [host]
  cases h' : (List.range L.length).find? fun j => subsetB N (clique L j) with
  | none =>
    obtain ⟨i, hi, hN⟩ := h
    exact absurd (subsetB_iff.2 hN) (List.find?_eq_none.1 h' i (List.mem_range.2 hi))
  | some j =>
    exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h'), subsetB_iff.1
      (List.find?_some (p := fun j => subsetB N (clique L j)) h')⟩

/-- Adding a vertex `v` whose neighbors `N` form a clique keeps the clique tree. -/
theorem IsListTree.insertVertex {R : ℕ → ℕ → Prop} (hR : ∀ u v, R u v → R v u) {S : Set ℕ}
    {L : List Node} (h : IsListTree R S L) {v : ℕ} (hv : v ∉ S) {N : List ℕ}
    (hN : ∀ u, u ∈ N ↔ u ∈ S ∧ R v u) (hNc : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → R a b) :
    IsListTree R (insert v S) (insertVertex N v L) := by
  have hvN : v ∉ N := fun h' => hv ((hN v).1 h').1
  have hvK (i : ℕ) : v ∉ clique L i := fun h' => hv (h.subset i v h')
  -- the new clique
  have hc : ∀ a ∈ v :: N, ∀ b ∈ v :: N, a ≠ b → R a b := by
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab
    · exact ha' ▸ ((hN b).1 hb').2
    · exact hb' ▸ hR _ _ ((hN a).1 ha').2
    · exact hNc a ha' b hb' hab
  have hs : ∀ u ∈ v :: N, u ∈ insert v S := by
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [Set.mem_insert _ _, Set.mem_insert_of_mem _ ((hN u).1 hu).1]
  -- a clique with the vertex `v` is in the new clique
  have hQ : ∀ Q ⊆ insert v S, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → R a b) → v ∈ Q → ∀ u ∈ Q, u ∈ v :: N := by
    intro Q hQS hQc hvQ u hu
    by_cases huv : u = v
    · simp [huv]
    · exact List.mem_cons_of_mem _
        ((hN u).2 ⟨(hQS hu).resolve_left huv, hQc v hvQ u hu (Ne.symm huv)⟩)
  by_cases hL : L = []
  · subst hL
    have hS : S = ∅ := by
      by_contra hne
      obtain ⟨i, hi, -⟩ := h.cover ∅ (Set.empty_subset _) (by simp)
        (Set.ne_empty_iff_nonempty.1 hne)
      simp at hi
    have hcl (i : ℕ) : clique [([], v :: N)] i = if i = 0 then v :: N else [] := by
      rcases i with _ | i <;> simp [clique]
    rw [ListConstruction.insertVertex, ite_eq_left rfl]
    refine ⟨fun i u hu => ?_, fun i a ha b hb => ?_, fun Q hQS hQc _ => ⟨0, by simp, ?_⟩, ?_,
      ?_, ?_⟩
    · rw [hcl] at hu
      split_ifs at hu
      exacts [hs u hu, by simp at hu]
    · rw [hcl] at ha hb
      split_ifs at ha hb
      exacts [hc a ha b hb, by simp at ha]
    · intro u hu
      have : u = v := by simpa [hS] using hQS hu
      simp [hcl, this]
    · intro i hi j hj _
      simp only [List.length_singleton] at hi hj
      omega
    · simp [path]
    · intro i hi h0
      simp only [List.length_singleton] at hi
      omega
  -- the host of the neighbors
  have hhost : ∃ i < L.length, ∀ u ∈ N, u ∈ clique L i := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, List.length_pos_iff.2 hL, fun u hu => absurd ((hN u).1 hu).1 (by simp)⟩
    · exact h.cover {u | u ∈ N} (fun u hu => ((hN u).1 hu).1) hNc hne
  obtain ⟨hj, hNj⟩ := host_spec hhost
  rw [ListConstruction.insertVertex, ite_eq_right hL]
  set j := host N L
  -- a clique without the vertex `v` is in an old clique
  have hQ' : ∀ Q ⊆ insert v S, (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → R a b) → v ∉ Q →
      ∃ i < L.length, ∀ u ∈ Q, u ∈ clique L i := by
    intro Q hQS hQc hvQ
    have hQS' : Q ⊆ S := fun u hu => (hQS hu).resolve_left fun h' => hvQ (h' ▸ hu)
    rcases Q.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
    · exact ⟨j, hj, by simp⟩
    · exact h.cover Q hQS' hQc ⟨q, hQS' hq⟩
  split_ifs with hsub
  · -- `v` joins the clique of the host
    have hNK : ∀ u, u ∈ clique L j ↔ u ∈ N := fun u => ⟨subsetB_iff.1 hsub u, hNj u⟩
    have hcl := clique_set (p := path L j) (c := v :: N) hj
    have hmono (i u : ℕ) (hu : u ∈ clique L i) :
        u ∈ clique (L.set j (path L j, v :: N)) i := by
      rw [hcl]
      split_ifs with hi
      · subst hi
        exact List.mem_cons_of_mem _ ((hNK u).1 hu)
      · exact hu
    have hback (i u : ℕ) (huv : u ≠ v) (hu : u ∈ clique (L.set j (path L j, v :: N)) i) :
        u ∈ clique L i := by
      rw [hcl] at hu
      split_ifs at hu with hi
      · subst hi
        exact hNj u ((List.mem_cons.1 hu).resolve_left huv)
      · exact hu
    have hvj (i : ℕ) (hi : v ∈ clique (L.set j (path L j, v :: N)) i) : i = j := by
      rw [hcl] at hi
      split_ifs at hi with hij
      exacts [hij, absurd hi (hvK i)]
    refine ⟨fun i u hu => ?_, fun i a ha b hb => ?_, fun Q hQS hQc _ => ?_, ?_, ?_, ?_⟩
    · rw [hcl] at hu
      split_ifs at hu
      exacts [hs u hu, Set.mem_insert_of_mem _ (h.subset i u hu)]
    · rw [hcl] at ha hb
      split_ifs at ha hb
      exacts [hc a ha b hb, h.isClique i a ha b hb]
    · rw [List.length_set]
      by_cases hvQ : v ∈ Q
      · exact ⟨j, hj, fun u hu => by simpa [hcl] using hQ Q hQS hQc hvQ u hu⟩
      · obtain ⟨i, hi, hiQ⟩ := hQ' Q hQS hQc hvQ
        exact ⟨i, hi, fun u hu => hmono i u (hiQ u hu)⟩
    · intro i hi k hk hik
      rw [List.length_set] at hi hk
      by_cases hij : i = j
      · subst hij
        exact (hvj k (hik v (by simp [hcl]))).symm
      · refine h.antichain i hi k hk fun u hu => hback k u ?_ (hik u (hmono i u hu))
        rintro rfl
        exact hvK i hu
    · rw [path_set hj]
      exact h.path_zero
    · intro i hi h0
      rw [List.length_set] at hi
      obtain ⟨l, hl, hpath, hcommon⟩ := h.parent i hi h0
      refine ⟨l, hl, by rw [path_set hj, path_set hj, hpath], fun k hk u hu hu' => ?_⟩
      have huv : u ≠ v := by
        rintro rfl
        exact hk.ne ((hvj k hu').trans (hvj i hu).symm)
      exact hmono l u (hcommon k hk u (hback i u huv hu) (hback k u huv hu'))
  · -- a new clique whose parent is the host
    have hlen : (L ++ [(path L j ++ [j], v :: N)]).length = L.length + 1 := by simp
    have hcl {i : ℕ} (hi : i < L.length) := clique_append_of_lt hi (path L j ++ [j], v :: N)
    have hcl' := clique_append_self L (path L j ++ [j], v :: N)
    have hcase {i u : ℕ} (hu : u ∈ clique (L ++ [(path L j ++ [j], v :: N)]) i) :
        (i < L.length ∧ u ∈ clique L i) ∨ (i = L.length ∧ u ∈ v :: N) := by
      have hi := lt_length_of_mem_clique hu
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · exact .inl ⟨hi, by rwa [hcl hi] at hu⟩
      · exact .inr ⟨hi, by rwa [hi, hcl'] at hu⟩
    refine ⟨fun i u hu => ?_, fun i a ha b hb => ?_, fun Q hQS hQc _ => ?_, ?_, ?_, ?_⟩
    · rcases hcase hu with ⟨-, hu⟩ | ⟨-, hu⟩
      exacts [Set.mem_insert_of_mem _ (h.subset i u hu), hs u hu]
    · rcases hcase ha with ⟨hi, ha⟩ | ⟨hi, ha⟩ <;> rcases hcase hb with ⟨hi', hb⟩ | ⟨hi', hb⟩
      · exact h.isClique i a ha b hb
      · omega
      · omega
      · exact hc a ha b hb
    · by_cases hvQ : v ∈ Q
      · exact ⟨L.length, by simp, fun u hu => by simpa [hcl'] using hQ Q hQS hQc hvQ u hu⟩
      · obtain ⟨i, hi, hiQ⟩ := hQ' Q hQS hQc hvQ
        exact ⟨i, by omega, fun u hu => by rw [hcl hi]; exact hiQ u hu⟩
    · intro i hi k hk hik
      rw [hlen] at hi hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [hcl hi, hcl hk] at hik
        exact h.antichain i hi k hk hik
      · rw [hcl hi, hcl'] at hik
        have hiN : ∀ u ∈ clique L i, u ∈ N := fun u hu =>
          (List.mem_cons.1 (hik u hu)).resolve_left fun h' => hvK i (h' ▸ hu)
        have := h.antichain i hi j hj fun u hu => hNj u (hiN u hu)
        exact absurd (subsetB_iff.2 (this ▸ hiN)) hsub
      · rw [hcl', hcl hk] at hik
        exact absurd (hik v (by simp)) (hvK k)
      · rfl
    · rw [path_append_of_lt (List.length_pos_iff.2 hL)]
      exact h.path_zero
    · intro i hi h0
      rw [hlen] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · obtain ⟨l, hl, hpath, hcommon⟩ := h.parent i hi h0
        refine ⟨l, hl, by rw [path_append_of_lt hi, path_append_of_lt (hl.trans hi), hpath], ?_⟩
        intro k hk u hu hu'
        rw [hcl (hl.trans hi)]
        rw [hcl hi] at hu
        rw [hcl (hk.trans hi)] at hu'
        exact hcommon k hk u hu hu'
      · refine ⟨j, hj, by rw [path_append_self, path_append_of_lt hj], fun k hk u hu hu' => ?_⟩
        rw [hcl hj]
        rw [hcl'] at hu
        rw [hcl hk] at hu'
        exact hNj u ((List.mem_cons.1 hu).resolve_left fun h' => hvK k (h' ▸ hu'))

/-! ### The elimination order -/

/-- A graph on fewer vertices is an induced subgraph. -/
theorem isChordal_graph_of_subset {X Y : List ℕ} {E : List (ℕ × ℕ)} (h : ∀ v ∈ Y, v ∈ X)
    (hG : IsChordal (graph (X, E))) : IsChordal (graph (Y, E)) := by
  intro n hn
  refine ⟨fun e => (hG n hn).false ?_⟩
  refine e.trans ⟨⟨fun v => ⟨v.1, h v.1 v.2⟩, fun u v huv => ?_⟩, ?_⟩
  · exact Subtype.ext (congrArg (fun w : {v // v ∈ X} => w.1) huv)
  · intro u v
    exact graph_adj_iff_adjB.trans (graph_adj_iff_adjB (X := Y) (u := u) (v := v)).symm

/-- **Dirac's theorem** for the graph on the remaining vertices: the search succeeds. -/
theorem exists_simplicialB {S : List ℕ} {E : List (ℕ × ℕ)} (hS : S ≠ [])
    (hG : IsChordal (graph (S, E))) : ∃ v ∈ S, simplicialB E S v = true := by
  obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil S hS
  have : Nonempty {v // v ∈ (S, E).1} := ⟨⟨w, hw⟩⟩
  obtain ⟨v, hv⟩ := exists_isSimplicial hG
  refine ⟨v.1, v.2, simplicialB_iff.2 fun a ha b hb hva hvb hab => ?_⟩
  exact graph_adj_iff_adjB.1 (hv (graph_adj_iff_adjB.2 hva : (graph (S, E)).Adj v ⟨a, ha⟩)
    (graph_adj_iff_adjB.2 hvb : (graph (S, E)).Adj v ⟨b, hb⟩) fun h => hab (congrArg Subtype.val h))

/-- Adding the vertices of `o`, in this order, leads from any clique tree of the graph on the
vertices `S` to a clique tree of the graph on the vertices `W`. -/
def Completes (E : List (ℕ × ℕ)) (W S o : List ℕ) : Prop :=
  ∀ (S' : List ℕ) (L : List Node), (∀ u, u ∈ S' ↔ u ∈ S) →
    IsListTree (fun u v => adjB E u v = true) {u | u ∈ S'} L →
      IsListTree (fun u v => adjB E u v = true) {u | u ∈ W} (o.foldl (treeStep E) (S', L)).2

/-- A step of the elimination keeps the property, and removes a vertex as long as there is one. -/
theorem Completes.eliminationStep {E : List (ℕ × ℕ)} {W : List ℕ} {st : List ℕ × List ℕ}
    (h : Completes E W st.1 st.2) (hG : IsChordal (graph (st.1, E))) :
    Completes E W (eliminationStep E st).1 (eliminationStep E st).2 ∧
      (∀ u ∈ (eliminationStep E st).1, u ∈ st.1) ∧
        (eliminationStep E st).1.length ≤ st.1.length - 1 := by
  rw [ListConstruction.eliminationStep]
  cases h' : st.1.find? (simplicialB E st.1) with
  | none =>
    refine ⟨h, fun u hu => hu, ?_⟩
    by_contra hlen
    have hne : st.1 ≠ [] := fun h0 => hlen (by simp [h0])
    obtain ⟨v, hv, hsimp⟩ := exists_simplicialB hne hG
    exact List.find?_eq_none.1 h' v hv hsimp
  | some v =>
    have hv := List.mem_of_find?_eq_some h'
    have hsimp := simplicialB_iff.1 (List.find?_some h')
    refine ⟨fun S' L hS' hL => ?_, fun u hu => (List.mem_filter.1 hu).1, ?_⟩
    · have hS'' (u : ℕ) : u ∈ S' ↔ u ∈ st.1 ∧ u ≠ v := by simpa using hS' u
      refine h (v :: S') (insertVertex (S'.filter (adjB E v)) v L) (fun u => ?_) ?_
      · rw [List.mem_cons, hS'']
        by_cases huv : u = v
        · simp [huv, hv]
        · simp [huv]
      · have hset : {u | u ∈ v :: S'} = insert v {u | u ∈ S'} := by
          ext u
          simp
        rw [hset]
        refine hL.insertVertex (fun a b hab => by rwa [adjB_comm])
          (fun hvS => ((hS'' v).1 hvS).2 rfl) (fun u => by simp) fun a ha b hb hab => ?_
        obtain ⟨ha, hva⟩ := List.mem_filter.1 ha
        obtain ⟨hb, hvb⟩ := List.mem_filter.1 hb
        exact hsimp a ((hS'' a).1 ha).1 b ((hS'' b).1 hb).1 hva hvb hab
    · have : (st.1.filter fun u => decide (u ≠ v)).length < st.1.length :=
        List.length_filter_lt_length_iff_exists.2 ⟨v, hv, by simp⟩
      simpa using Nat.le_sub_one_of_lt this

/-- **Theorem 3.8**, the construction: the list built by the algorithm is a clique tree of a chordal
graph. -/
theorem isListTree_cliqueTree {W : List ℕ} {E : List (ℕ × ℕ)} (hG : IsChordal (graph (W, E))) :
    IsListTree (fun u v => adjB E u v = true) {u | u ∈ W} (cliqueTree E W) := by
  have key (k : ℕ) : Completes E W ((ListConstruction.eliminationStep E)^[k] (W, [])).1
      ((ListConstruction.eliminationStep E)^[k] (W, [])).2 ∧
      (∀ u ∈ ((ListConstruction.eliminationStep E)^[k] (W, [])).1, u ∈ W) ∧
        ((ListConstruction.eliminationStep E)^[k] (W, [])).1.length ≤ W.length - k := by
    induction k with
    | zero =>
      refine ⟨fun S' L hS' hL => ?_, fun u hu => hu, le_rfl⟩
      have : {u | u ∈ W} = {u | u ∈ S'} := Set.ext fun u => (hS' u).symm
      rw [this]
      exact hL
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h₁, h₂, h₃⟩ := ih
      obtain ⟨h₄, h₅, h₆⟩ := h₁.eliminationStep (isChordal_graph_of_subset h₂ hG)
      exact ⟨h₄, fun u hu => h₂ u (h₅ u hu), by omega⟩
  obtain ⟨h₁, -, h₃⟩ := key W.length
  have hnil : ((ListConstruction.eliminationStep E)^[W.length] (W, [])).1 = [] :=
    List.length_eq_zero_iff.1 (by omega)
  refine h₁ [] [] (fun u => by rw [hnil]) ?_
  simpa using isListTree_nil _

end Peleg1989.ListConstruction
