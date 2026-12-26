module

public import Peleg1989.Basic.Combinatorics.RankedTree
public import Peleg1989.Section3.Algorithm.CliqueTreeList
public import Peleg1989.Section3.Algorithm.RootedList

/-! # Section 3: the rooted clique tree of a list of nodes

A list `L` with `IsListTree` gives a clique tree of the graph as in Theorem 3.8, rooted at its first
node, whose nodes are numbered by their positions in `L`. -/

@[expose] public section

namespace Peleg1989.ListConstruction

variable {W : List ℕ} {E : List (ℕ × ℕ)} {L : List Node}

namespace IsListTree

variable {R : ℕ → ℕ → Prop} {S : Set ℕ}

/-- A clique tree of a graph with a vertex has a node. -/
theorem length_pos (h : IsListTree R S L) (hS : S.Nonempty) : 0 < L.length := by
  obtain ⟨i, hi, -⟩ := h.cover ∅ (Set.empty_subset _) (by simp) hS
  omega

/-- Every vertex is in the clique of a node. -/
theorem exists_mem (h : IsListTree R S L) {w : ℕ} (hw : w ∈ S) :
    ∃ i < L.length, w ∈ clique L i := by
  obtain ⟨i, hi, hQ⟩ := h.cover {w} (by simpa using hw)
    (by rintro u rfl v rfl huv; exact absurd rfl huv) ⟨w, hw⟩
  exact ⟨i, hi, hQ w rfl⟩

/-- The maximal cliques of a graph with a vertex are not empty. -/
theorem clique_ne_nil (h : IsListTree R S L) (hS : S.Nonempty) {i : ℕ} (hi : i < L.length) :
    clique L i ≠ [] := by
  intro hnil
  obtain ⟨w, hw⟩ := hS
  obtain ⟨k, hk, hwk⟩ := h.exists_mem hw
  rw [← h.antichain i hi k hk (by simp [hnil]), hnil] at hwk
  simp at hwk

/-- The parent of a node is before it. -/
theorem lt_of_path_eq (h : IsListTree R S L) {i j : ℕ} (hi : i < L.length)
    (hij : path L i = path L j ++ [j]) : j < i ∧ ∀ k < i, ∀ u ∈ clique L i, u ∈ clique L k →
      u ∈ clique L j := by
  have h0 : 0 < i := by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [h.path_zero] at hij
    · exact h0
  obtain ⟨l, hl, hpath, hcommon⟩ := h.parent i hi h0
  obtain ⟨-, hjl⟩ := List.append_inj' (hij.symm.trans hpath) rfl
  obtain rfl : j = l := by simpa using hjl
  exact ⟨hl, hcommon⟩

end IsListTree

/-- The graph on the vertices `W` with the edges `E` has the list `L` as its clique tree. -/
abbrev IsCliqueTreeList (E : List (ℕ × ℕ)) (W : List ℕ) (L : List Node) : Prop :=
  IsListTree (fun u v => adjB E u v = true) {u | u ∈ W} L

/-- The cliques of the nodes are maximal. -/
theorem IsListTree.maximal_clique (h : IsCliqueTreeList E W L) (hW : W ≠ []) {i : ℕ}
    (hi : i < L.length) :
    Maximal (graph (W, E)).IsClique {v : {v // v ∈ W} | v.1 ∈ clique L i} := by
  refine ⟨fun u hu v hv huv => graph_adj_iff_adjB.2
    (h.isClique i u.1 hu v.1 hv fun h' => huv (Subtype.ext h')), fun Q hQ hle v hv => ?_⟩
  obtain ⟨k, hk, hQk⟩ := h.cover (Subtype.val '' Q) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      exact graph_adj_iff_adjB.1 (hQ hu hv fun h' => huv (congrArg Subtype.val h')))
    (List.exists_mem_of_ne_nil W hW)
  have hik := h.antichain i hi k hk fun u hu =>
    hQk u ⟨⟨u, h.subset i u hu⟩, hle (a := ⟨u, h.subset i u hu⟩) hu, rfl⟩
  exact hik ▸ hQk v.1 ⟨v, hv, rfl⟩

/-- The maximal clique of the node `i`, and that of the root for `i ≥ L.length`. -/
def nodeClique (h : IsCliqueTreeList E W L) (hW : W ≠ []) (i : ℕ) : MaxClique (graph (W, E)) :=
  ⟨{v : {v // v ∈ W} | v.1 ∈ clique L (if i < L.length then i else 0)},
    h.maximal_clique hW (by
      split_ifs with hi
      exacts [hi, h.length_pos (List.exists_mem_of_ne_nil W hW)])⟩

section

variable (h : IsCliqueTreeList E W L) (hW : W ≠ [])

/-- The vertices of the maximal clique of the node `i` are those listed in `clique L i`. -/
theorem mem_nodeClique {i : ℕ} (hi : i < L.length) {v : {v // v ∈ W}} :
    v ∈ (nodeClique h hW i).1 ↔ v.1 ∈ clique L i := by
  change v.1 ∈ clique L (if i < L.length then i else 0) ↔ _
  simp only [hi, ↓reduceIte]

/-- Different nodes have different maximal cliques. -/
theorem nodeClique_injective : ∀ i < L.length, ∀ j < L.length,
    nodeClique h hW i = nodeClique h hW j → i = j := by
  intro i hi j hj hij
  refine h.antichain i hi j hj fun u hu => ?_
  have hu' : (⟨u, h.subset i u hu⟩ : {v // v ∈ W}) ∈ (nodeClique h hW i).1 :=
    (mem_nodeClique h hW hi).2 hu
  rw [hij] at hu'
  exact (mem_nodeClique h hW hj).1 hu'

/-- Every maximal clique is the clique of a node. -/
theorem nodeClique_surjective (A : MaxClique (graph (W, E))) :
    ∃ i < L.length, nodeClique h hW i = A := by
  obtain ⟨i, hi, hA⟩ := h.cover (Subtype.val '' A.1) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
      exact graph_adj_iff_adjB.1 (A.2.1 hu hv fun h' => huv (congrArg Subtype.val h')))
    (List.exists_mem_of_ne_nil W hW)
  refine ⟨i, hi, Subtype.ext (A.2.eq_of_subset (nodeClique h hW i).2.1 fun v hv => ?_).symm⟩
  exact (mem_nodeClique h hW hi).2 (hA v.1 ⟨v, hv, rfl⟩)

/-- The tree of the list: every node but the root is adjacent to its parent. -/
def treeGraph : SimpleGraph (MaxClique (graph (W, E))) where
  Adj A B := ∃ i < L.length, ∃ j < L.length, nodeClique h hW i = A ∧ nodeClique h hW j = B ∧
    (path L i = path L j ++ [j] ∨ path L j = path L i ++ [i])
  symm := ⟨fun _ _ ⟨i, hi, j, hj, hA, hB, hij⟩ => ⟨j, hj, i, hi, hB, hA, hij.symm⟩⟩
  loopless := ⟨fun _ ⟨i, hi, j, hj, hA, hB, hij⟩ => by
    obtain rfl := nodeClique_injective h hW i hi j hj (hA.trans hB.symm)
    rcases hij with hij | hij <;> simpa using congrArg List.length hij⟩

/-- Two nodes are adjacent in the tree when one is the parent of the other. -/
theorem treeGraph_adj {i j : ℕ} (hi : i < L.length) (hj : j < L.length) :
    (treeGraph h hW).Adj (nodeClique h hW i) (nodeClique h hW j) ↔
      path L i = path L j ++ [j] ∨ path L j = path L i ++ [i] := by
  constructor
  · rintro ⟨i', hi', j', hj', hA, hB, hij⟩
    obtain rfl := nodeClique_injective h hW i' hi' i hi hA
    obtain rfl := nodeClique_injective h hW j' hj' j hj hB
    exact hij
  · exact fun hij => ⟨i, hi, j, hj, rfl, rfl, hij⟩

/-- **Theorem 3.8**: the tree of the list is a clique tree. -/
theorem isCliqueTree_treeGraph : IsCliqueTree (graph (W, E)) (treeGraph h hW) := by
  choose rank hrank hrank' using nodeClique_surjective h hW
  have hr {i : ℕ} (hi : i < L.length) : rank (nodeClique h hW i) = i :=
    nodeClique_injective h hW _ (hrank _) i hi (hrank' _)
  have hadj (A B : MaxClique (graph (W, E))) : (treeGraph h hW).Adj A B ↔
      path L (rank A) = path L (rank B) ++ [rank B] ∨
        path L (rank B) = path L (rank A) ++ [rank A] := by
    rw [← treeGraph_adj h hW (hrank A) (hrank B), hrank', hrank']
  have hne (A B : MaxClique (graph (W, E))) (hAB : (treeGraph h hW).Adj A B) :
      rank A ≠ rank B := by
    rcases (hadj A B).1 hAB with h' | h'
    exacts [(h.lt_of_path_eq (hrank A) h').1.ne', (h.lt_of_path_eq (hrank B) h').1.ne]
  have hunique (A B B' : MaxClique (graph (W, E))) (hB : (treeGraph h hW).Adj A B)
      (hB' : (treeGraph h hW).Adj A B') (hlt : rank B < rank A) (hlt' : rank B' < rank A) :
      B = B' := by
    have key {C : MaxClique (graph (W, E))} (hC : (treeGraph h hW).Adj A C)
        (hlt : rank C < rank A) : path L (rank A) = path L (rank C) ++ [rank C] := by
      rcases (hadj A C).1 hC with h' | h'
      · exact h'
      · exact absurd (h.lt_of_path_eq (hrank C) h').1 hlt.asymm
    obtain ⟨-, hBB⟩ := List.append_inj' ((key hB hlt).symm.trans (key hB' hlt')) rfl
    rw [← hrank' B, ← hrank' B', show rank B = rank B' by simpa using hBB]
  constructor
  · refine SimpleGraph.isTree_of_rank (nodeClique h hW 0) rank hne (fun A hA => ?_) hunique
    have h0 : 0 < rank A := Nat.pos_of_ne_zero fun h0 => hA (by rw [← h0, hrank'])
    obtain ⟨j, hj, hpath, -⟩ := h.parent (rank A) (hrank A) h0
    have hrj := hr (hj.trans (hrank A))
    exact ⟨nodeClique h hW j, (hadj _ _).2 (.inl (by rw [hrj, hpath])), by rwa [hrj]⟩
  · intro v
    classical
    have hex : ∃ i, i < L.length ∧ v.1 ∈ clique L i := h.exists_mem v.2
    obtain ⟨ht, hvt⟩ := Nat.find_spec hex
    set t := Nat.find hex
    have hmem (A : MaxClique (graph (W, E))) : v ∈ A.1 ↔ v.1 ∈ clique L (rank A) := by
      rw [← mem_nodeClique h hW (hrank A), hrank']
    refine SimpleGraph.isTree_of_rank ⟨nodeClique h hW t, (mem_nodeClique h hW ht).2 hvt⟩
      (fun A => rank A.1) (fun A B hAB => hne _ _ hAB) (fun A hA => ?_)
      fun A B B' hB hB' hlt hlt' => Subtype.ext (hunique _ _ _ hB hB' hlt hlt')
    have hvA := (hmem A.1).1 A.2
    have hle : t ≤ rank A.1 := Nat.find_min' hex ⟨hrank A.1, hvA⟩
    have hlt : t < rank A.1 := lt_of_le_of_ne hle fun he =>
      hA (Subtype.ext (by rw [← hrank' A.1, ← he]))
    obtain ⟨j, hj, hpath, hcommon⟩ := h.parent (rank A.1) (hrank A.1) (by omega)
    have hrj := hr (hj.trans (hrank A.1))
    refine ⟨⟨nodeClique h hW j, (mem_nodeClique h hW (hj.trans (hrank A.1))).2
      (hcommon t hlt v.1 hvA hvt)⟩, (hadj _ _).2 (.inl ?_), ?_⟩
    · change path L (rank A.1) = path L (rank (nodeClique h hW j)) ++ [rank (nodeClique h hW j)]
      rw [hrj, hpath]
    · change rank (nodeClique h hW j) < rank A.1
      rwa [hrj]

/-- The clique tree of the list, rooted at its first node. -/
def rootedTree : RootedCliqueTree (graph (W, E)) where
  tree := treeGraph h hW
  isCliqueTree := isCliqueTree_treeGraph h hW
  root := nodeClique h hW 0

/-- The nodes of the rooted clique tree are numbered by their positions in the list. -/
theorem isNumbered_rootedTree :
    (rootedTree h hW).IsNumbered L.length (nodeClique h hW) (path L) where
  root := rfl
  injective := nodeClique_injective h hW
  surjective := nodeClique_surjective h hW
  path_zero := h.path_zero
  parent i hi h0 := by
    obtain ⟨j, hj, hpath, -⟩ := h.parent i hi h0
    exact ⟨j, hj, hpath, (treeGraph_adj h hW (hj.trans hi) hi).2 (.inr hpath)⟩

end

end Peleg1989.ListConstruction
