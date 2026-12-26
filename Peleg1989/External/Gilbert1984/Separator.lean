module

public import Peleg1989.Basic.Chordal.Defs
import Peleg1989.Basic.Chordal.CliqueTree
import Peleg1989.External.Gavril1974.CliqueTree

/-! # Gilbert, Rose and Edenbrandt 1984: separating cliques of chordal graphs -/

@[expose] public section

namespace External.Gilbert1984

open Peleg1989 SimpleGraph

/-- Gilbert, Rose and Edenbrandt (1984), cited as Theorem 3.4: every `n`-vertex chordal graph `G`
contains a maximal clique `C` such that if the vertices in `C` are deleted from `G`, every connected
component in the graph induced by any remaining vertices is of size at most `n / 2`.

Proof (not necessarily the source's): take a clique tree of `G` (Theorem 3.8). The maximal cliques
that meet a given connected set of vertices form a subtree. Two connected sets with more than `n /
2` vertices each have a common vertex, so their subtrees have a common node. By the Helly property
of subtrees, some maximal clique `C` meets every connected set with more than `n / 2` vertices. A
component of `G - C` is connected and does not meet `C`, so it has at most `n / 2` vertices. -/
theorem exists_separating_clique {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsChordal G) :
    ∃ C : MaxClique G, ∀ c : (G.induce (C.1)ᶜ).ConnectedComponent,
      2 * c.supp.ncard ≤ Nat.card V := by
  obtain ⟨T, hT⟩ := (External.Gavril1974.isChordal_iff_exists_isCliqueTree G).mp hG
  obtain ⟨C, hC⟩ := hT.isTree.exists_forall_mem
    (fun X : {X : Set V // (G.induce X).Preconnected ∧ Nat.card V < 2 * X.ncard} =>
      {K : MaxClique G | (K.1 ∩ X.1).Nonempty})
    (fun X => hT.preconnected_induce_inter X.2.1) fun ⟨X, _, hX⟩ ⟨Y, _, hY⟩ => by
      obtain ⟨x, hxX, hxY⟩ : (X ∩ Y).Nonempty := by
        rw [← Set.not_disjoint_iff_nonempty_inter]
        intro h
        have h1 := Set.ncard_union_eq h
        have h2 := Set.ncard_le_card (X ∪ Y)
        omega
      obtain ⟨K, hK⟩ := exists_maxClique_mem G x
      exact ⟨K, ⟨x, hK, hxX⟩, ⟨x, hK, hxY⟩⟩
  refine ⟨C, fun c => ?_⟩
  by_contra! hc
  have hcard : (Subtype.val '' c.supp).ncard = c.supp.ncard :=
    Set.ncard_image_of_injective _ Subtype.val_injective
  have hconn : (G.induce (Subtype.val '' c.supp)).Preconnected := by
    refine c.connected_toSimpleGraph.preconnected.map
      (H := G.induce (Subtype.val '' c.supp)) ⟨fun x => ⟨x.1.1, x.1, x.2, rfl⟩, fun h => h⟩ ?_
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨x, hxC, ⟨y, -, rfl⟩⟩ := hC ⟨_, hconn, by rwa [hcard]⟩
  exact y.2 hxC

end External.Gilbert1984
