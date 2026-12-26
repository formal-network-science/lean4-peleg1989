module

public import Peleg1989.Basic.Chordal.Defs
import Peleg1989.Basic.Chordal.MaxClique
import Peleg1989.Basic.Chordal.Tree

/-! # Buneman 1974 and Gavril 1974: chordal graphs are the graphs with a clique tree -/

@[expose] public section

namespace External.Gavril1974

open Peleg1989 SimpleGraph

/-- For every finite set `W` of vertices of a chordal graph there is a tree `T` whose nodes `i` are
in bijection with the maximal cliques `bag i` of the graph induced by `W`, such that the nodes whose
cliques contain a given vertex of `W` induce a subtree.

Proof (not necessarily the source's): induction on the size of `W`. Let `v ∈ W` be a vertex whose
neighbors in `W` form a clique `N` (Dirac's theorem), and `K` a maximal clique of `W \ {v}` that
contains `N`. If `N = K`, the clique `N ∪ {v}` takes the place of `K` in the tree of `W \ {v}`.
Otherwise the tree gets a new leaf, the clique `N ∪ {v}`, attached to `K`. -/
private theorem exists_isTree_maxCliquesIn {V : Type*} {G : SimpleGraph V} (hG : IsChordal G)
    {W : Set V} (hW : W.Finite) :
    ∃ (ι : Type) (T : SimpleGraph ι) (bag : ι → Set V), T.IsTree ∧ Function.Injective bag ∧
      (∀ K, K ∈ maxCliquesIn G W ↔ ∃ i, bag i = K) ∧
      ∀ v ∈ W, (T.induce {i | v ∈ bag i}).Connected := by
  classical
  induction hn : W.ncard generalizing W with
  | zero =>
    rw [Set.ncard_eq_zero hW] at hn
    subst hn
    refine ⟨Unit, ⊥, fun _ => ∅, IsTree.of_subsingleton, Function.injective_of_subsingleton _,
      fun K => ⟨fun hK => ⟨(), (Set.subset_empty_iff.mp hK.1.1).symm⟩, ?_⟩, by simp⟩
    rintro ⟨-, rfl⟩
    exact ⟨⟨subset_rfl, isClique_empty⟩, fun L hL _ => hL.1⟩
  | succ n ih =>
    obtain ⟨v, hv, hN⟩ := exists_isClique_inter_neighborSet hG hW
      (Set.nonempty_of_ncard_ne_zero (by omega))
    have hW' : (W \ {v}).Finite := hW.subset Set.sdiff_subset
    obtain ⟨ι, T, bag, hT, hinj, hbag, hsub⟩ :=
      ih hW' (by rw [Set.ncard_sdiff_singleton_of_mem hv, hn, Nat.add_sub_cancel])
    have hiff := fun K => mem_maxCliquesIn_iff (K := K) hv hN
    set N : Set V := W ∩ G.neighborSet v with hNdef
    have hNW : N ⊆ W \ {v} := fun x hx => ⟨hx.1, fun h => G.loopless.irrefl v (h ▸ hx.2)⟩
    have hvbag : ∀ i, v ∉ bag i := fun i h => (((hbag _).mpr ⟨i, rfl⟩).1.1 h).2 rfl
    obtain ⟨K, hK, hNK⟩ := exists_subset_mem_maxCliquesIn hW' hNW hN
    obtain ⟨i₀, rfl⟩ := (hbag K).mp hK
    by_cases hNi : bag i₀ = N
    · -- The clique `N ∪ {v}` takes the place of `N`.
      have hmem : ∀ i, v ∈ (if i = i₀ then insert v N else bag i) ↔ i = i₀ := by
        intro i
        by_cases hi : i = i₀ <;> simp [hi, hvbag]
      refine ⟨ι, T, fun i => if i = i₀ then insert v N else bag i, hT, ?_, fun K => ?_, ?_⟩
      · intro i j hij
        have h1 := hmem i
        have h2 := hmem j
        simp only at hij
        rw [hij, h2] at h1
        by_cases hi : i = i₀
        · rw [hi, h1.mpr hi]
        · have hj : j ≠ i₀ := fun h => hi (h1.mp h)
          rw [ite_eq_right hi, ite_eq_right hj] at hij
          exact hinj hij
      · rw [hiff, hbag]
        constructor
        · rintro (rfl | ⟨⟨i, rfl⟩, hne⟩)
          · exact ⟨i₀, by simp⟩
          · exact ⟨i, ite_eq_right fun h => hne ((congrArg bag h).trans hNi)⟩
        · rintro ⟨i, rfl⟩
          by_cases hi : i = i₀
          · simp [hi]
          · exact Or.inr ⟨⟨i, (ite_eq_right hi).symm⟩, fun h =>
              hi (hinj (((ite_eq_right hi).symm.trans h).trans hNi.symm))⟩
      · intro u hu
        by_cases huv : u = v
        · subst huv
          have h : {i | u ∈ (if i = i₀ then insert u N else bag i)} = {i₀} := Set.ext hmem
          rw [h]
          exact Connected.of_subsingleton
        · have h : {i | u ∈ (if i = i₀ then insert v N else bag i)} = {i | u ∈ bag i} := by
            ext i
            by_cases hi : i = i₀ <;> simp [hi, huv, hNi]
          rw [h]
          exact hsub u ⟨hu, huv⟩
    · -- The clique `N ∪ {v}` is a new leaf, attached to `K`.
      have hNmax : N ∉ maxCliquesIn G (W \ {v}) := fun h =>
        hNi ((mem_maxCliquesIn.mp h).eq_of_subset hK.1 hNK).symm
      refine ⟨ι ⊕ Unit, T.addLeaf i₀, Sum.elim bag fun _ => insert v N, hT.addLeaf i₀, ?_,
        fun K => ?_, ?_⟩
      · refine hinj.sumElim (Function.injective_of_subsingleton _) fun i _ h => hvbag i ?_
        rw [h]
        exact Set.mem_insert _ _
      · rw [hiff, hbag]
        constructor
        · rintro (rfl | ⟨⟨i, rfl⟩, -⟩)
          · exact ⟨.inr (), rfl⟩
          · exact ⟨.inl i, rfl⟩
        · rintro ⟨i | i, rfl⟩
          · exact Or.inr ⟨⟨i, rfl⟩, fun h => hNmax (h ▸ (hbag _).mpr ⟨i, rfl⟩)⟩
          · exact Or.inl rfl
      · intro u hu
        by_cases huv : u = v
        · subst huv
          have h : {i | u ∈ Sum.elim bag (fun _ : Unit => insert u N) i} = {.inr ()} := by
            ext i
            rcases i with i | i <;> simp [hvbag]
          rw [h]
          exact Connected.of_subsingleton
        · by_cases huN : u ∈ N
          · have h : {i | u ∈ Sum.elim bag (fun _ : Unit => insert v N) i} =
                insert (.inr ()) (Sum.inl '' {i | u ∈ bag i}) := by
              ext i
              rcases i with i | i <;> simp [huN]
            rw [h]
            exact connected_induce_addLeaf_insert (hsub u ⟨hu, huv⟩) (hNK huN)
          · have h : {i | u ∈ Sum.elim bag (fun _ : Unit => insert v N) i} =
                Sum.inl '' {i | u ∈ bag i} := by
              ext i
              rcases i with i | i <;> simp [huN, huv]
            rw [h]
            exact connected_induce_addLeaf_image (hsub u ⟨hu, huv⟩)

/-- Buneman (1974) and Gavril (1974), cited as Theorem 3.8: `G = (V, E)` is a chordal
graph if and only if there exists an unrooted, undirected tree `T` over the vertex set `𝒦(G)` such
that for any vertex `v ∈ V` the set of maximal cliques containing `v` induces a subtree of `T`.

Proof (not necessarily the source's): a clique tree of a chordal graph is built by adding the
vertices one by one, each of them simplicial when it is added (`exists_isTree_maxCliquesIn`).
Conversely, let `T` be a clique tree with a root, and `W` a nonempty finite set of vertices. Take `v
∈ W` such that the top `K` of the subtree of `v` is as far from the root as possible. The subtree of
every neighbor of `v` in `W` meets the subtree of `v` and its top is not farther from the root, so
it contains `K`. The neighbors of `v` in `W` are thus in the clique `K`, and the existence of such a
vertex `v` in every `W` characterizes the chordal graphs. -/
theorem isChordal_iff_exists_isCliqueTree {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsChordal G ↔ ∃ T, IsCliqueTree G T := by
  constructor
  · intro hG
    obtain ⟨ι, T, bag, hT, hinj, hbag, hsub⟩ := exists_isTree_maxCliquesIn hG Set.finite_univ
    have hmax : ∀ i, Maximal G.IsClique (bag i) := fun i =>
      mem_maxCliquesIn_univ.mp ((hbag _).mpr ⟨i, rfl⟩)
    let e : ι ≃ MaxClique G := Equiv.ofBijective (fun i => ⟨bag i, hmax i⟩)
      ⟨fun i j h => hinj (congrArg Subtype.val h), fun K => by
        obtain ⟨i, hi⟩ := (hbag K.1).mp (mem_maxCliquesIn_univ.mpr K.2)
        exact ⟨i, Subtype.ext hi⟩⟩
    have hT' : (T.map e.toEmbedding).IsTree := (Iso.map e T).isTree_iff.mp hT
    refine ⟨T.map e.toEmbedding, hT', fun v => ⟨?_, hT'.isAcyclic.induce _⟩⟩
    refine (hsub v (Set.mem_univ v)).map
      (H := (T.map e.toEmbedding).induce {K : MaxClique G | v ∈ K.1})
      ⟨fun i => ⟨e i.1, i.2⟩, fun {i j} h => ?_⟩ ?_
    · exact (Iso.map e T).map_adj_iff.mpr h
    · rintro ⟨K, hK⟩
      obtain ⟨i, rfl⟩ := e.surjective K
      exact ⟨⟨i, hK⟩, rfl⟩
  · rintro ⟨T, hT, hsub⟩
    refine isChordal_iff_forall_finite_exists_isClique.mpr fun W hW hne => ?_
    have := hW.to_subtype
    have := hne.to_subtype
    obtain ⟨v, K, -, hK⟩ := hT.exists_forall_mem_of_inter
      (fun v : W => {K : MaxClique G | v.1 ∈ K.1}) (fun v => (hsub v).connected.preconnected)
      fun v => Set.nonempty_coe_sort.mp (hsub v).connected.nonempty
    have hKW : ∀ x ∈ W ∩ G.neighborSet v, x ∈ K.1 := by
      rintro x ⟨hxW, hvx⟩
      obtain ⟨L, hvL, hxL⟩ := exists_maxClique_mem_mem hvx
      exact hK ⟨x, hxW⟩ ⟨L, hvL, hxL⟩
    exact ⟨v, v.2, K.2.prop.subset hKW⟩

/-- Buneman (1974) and Gavril (1974), cited as Theorem 3.8, second part: the subtrees corresponding
to distinct vertices `v, w ∈ V` intersect if and only if `v` and `w` are adjacent.

Proof (not necessarily the source's): two distinct vertices of a clique are adjacent, and the clique
`{v, w}` of two adjacent vertices is contained in a maximal clique. -/
theorem exists_mem_maxClique_iff {V : Type*} [Finite V] (G : SimpleGraph V) {v w : V}
    (hvw : v ≠ w) : (∃ K : MaxClique G, v ∈ K.1 ∧ w ∈ K.1) ↔ G.Adj v w := by
  refine ⟨?_, exists_maxClique_mem_mem⟩
  rintro ⟨K, hv, hw⟩
  exact K.2.prop hv hw hvw

end External.Gavril1974
