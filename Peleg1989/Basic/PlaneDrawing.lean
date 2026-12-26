module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Peleg1989.Basic.SimpleRotation
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation

/-! # The number of edges of a graph drawn in the plane

A simple graph with `n ≥ 3` vertices that is drawn in the plane without crossings, with arbitrary
simple curves as edges, has at most `3n - 6` edges.

Proof: the drawing is a continuous embedding of the list of the edges, in the sense of the library
`cslib-frontier`, whose theorem on such embeddings gives a rotation system of genus zero: the cyclic
order in which the edges leave each vertex, with Euler's formula in each component. The bound is
that of `Peleg1989.IsSimpleList.length_edges_add_six_le`. -/

@[expose] public section

namespace Peleg1989

open Cslib.Complexity.Graph Set

/-- A drawing of a simple graph in the plane without crossings is an embedding of a simple list of
edges with as many edges as the graph. -/
private theorem exists_isEmbedding {n : ℕ} {G : SimpleGraph (Fin n)} {x : Fin n → ℂ}
    {γ : G.edgeSet → C(unitInterval, ℂ)} (hx : Function.Injective x)
    (hγ : ∀ e, Function.Injective (γ e) ∧ ∃ u v, e.1 = s(u, v) ∧ γ e 0 = x u ∧ γ e 1 = x v)
    (hγx : ∀ e, ∀ s ∈ Ioo 0 1, γ e s ∉ range x)
    (hγγ : ∀ e f, e ≠ f → ∀ s ∈ Ioo 0 1, ∀ s' ∈ Ioo 0 1, γ e s ≠ γ f s') :
    ∃ (H : Cslib.Complexity.Graph) (D : ContinuousDrawing H), D.IsEmbedding ∧ IsSimpleList H ∧
      H.vertices = List.range n ∧ H.edges.length = G.edgeSet.ncard := by
  choose hinj a b hab ha hb using hγ
  let φ : Fin G.edgeSet.ncard ≃ G.edgeSet :=
    (Finite.equivFinOfCardEq (Nat.card_coe_set_eq G.edgeSet)).symm
  let H : Cslib.Complexity.Graph :=
    ⟨List.range n, List.ofFn fun i => ((a (φ i) : ℕ), (b (φ i) : ℕ))⟩
  have hlen : H.edges.length = G.edgeSet.ncard := List.length_ofFn
  let ψ : Fin H.edges.length ≃ G.edgeSet := (finCongr hlen).trans φ
  have hends (i : Fin H.edges.length) :
      (H.edgeEndpoint i false, H.edgeEndpoint i true) = ((a (ψ i) : ℕ), (b (ψ i) : ℕ)) :=
    (Dart.edge_eq_vertices i).symm.trans (List.getElem_ofFn _)
  have hfst (i : Fin H.edges.length) : H.edgeEndpoint i false = a (ψ i) :=
    congrArg Prod.fst (hends i)
  have hsnd (i : Fin H.edges.length) : H.edgeEndpoint i true = b (ψ i) :=
    congrArg Prod.snd (hends i)
  let y : ℕ → ℂ := fun k => if h : k < n then x ⟨k, h⟩ else 0
  have hy (u : Fin n) : y u = x u := by simp [y]
  let D : ContinuousDrawing H :=
    { vertex := y
      route := fun i =>
        { toContinuousMap := γ (ψ i)
          source' := by rw [hfst, hy]; exact ha (ψ i)
          target' := by rw [hsnd, hy]; exact hb (ψ i) } }
  have hD (i : Fin H.edges.length) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
      ∃ s ∈ Ioo (0 : unitInterval) 1, (s : ℝ) = t ∧ (D.route i).extend t = γ (ψ i) s :=
    ⟨⟨t, ht.1.le, ht.2.le⟩, ⟨ht.1, ht.2⟩, rfl, (D.route i).extend_apply ⟨ht.1.le, ht.2.le⟩⟩
  have hmem {v : ℕ} (hv : v ∈ H.vertices) : ∃ u : Fin n, (u : ℕ) = v :=
    ⟨⟨v, List.mem_range.mp hv⟩, rfl⟩
  have hne (i : Fin H.edges.length) : (a (ψ i) : ℕ) ≠ b (ψ i) := by
    have h := (ψ i).2
    rw [hab, SimpleGraph.mem_edgeSet] at h
    exact fun h' => h.ne (Fin.ext h')
  refine ⟨H, D, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, rfl, hlen⟩
  · intro v hv w hw h
    obtain ⟨v, rfl⟩ := hmem hv
    obtain ⟨w, rfl⟩ := hmem hw
    exact congrArg Fin.val (hx ((hy v).symm.trans (h.trans (hy w))))
  · intro i s hs t ht h
    obtain ⟨s', -, rfl, hs'⟩ := hD i hs
    obtain ⟨t', -, rfl, ht'⟩ := hD i ht
    exact congrArg Subtype.val (hinj (ψ i) (hs'.symm.trans (h.trans ht')))
  · intro i t ht v hv h
    obtain ⟨t', ht0, -, ht'⟩ := hD i ht
    obtain ⟨v, rfl⟩ := hmem hv
    exact hγx (ψ i) t' ht0 ⟨v, (hy v).symm.trans (h.symm.trans ht')⟩
  · intro i j hij s t hs ht h
    obtain ⟨s', hs0, -, hs'⟩ := hD i hs
    obtain ⟨t', ht0, -, ht'⟩ := hD j ht
    exact hγγ (ψ i) (ψ j) (ψ.injective.ne hij) s' hs0 t' ht0 (hs'.symm.trans (h.trans ht'))
  · intro v hv
    simp only [incidenceVertices, List.mem_flatMap, H, List.mem_ofFn] at hv
    obtain ⟨_, ⟨i, rfl⟩, hv⟩ := hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact List.mem_range.mpr (Fin.isLt _)
  · rintro ⟨i, _ | _⟩ h
    · exact hne i ((hfst i).symm.trans (h.trans (hsnd i)))
    · exact hne i ((hfst i).symm.trans (h.symm.trans (hsnd i)))
  · have hsym (d : Dart H) : (s(d.vertex, d.reverse.vertex) : Sym2 ℕ) = (ψ d.1).1.map (↑) := by
      rw [hab, Sym2.map_mk, ← hfst, ← hsnd]
      rcases d with ⟨i, _ | _⟩
      · rfl
      · exact Sym2.eq_swap
    intro d e h1 h2
    have hde : d.1 = e.1 := by
      refine ψ.injective (Subtype.ext (Sym2.map.injective Fin.val_injective ?_))
      rw [← hsym d, ← hsym e, h1, h2]
    obtain ⟨i, s⟩ := d
    obtain ⟨j, t⟩ := e
    obtain rfl : i = j := hde
    have hi := hne i
    rw [← hfst, ← hsnd] at hi
    cases s <;> cases t
    · rfl
    · exact absurd h1 hi
    · exact absurd h1.symm hi
    · rfl

/-- A simple graph with `n ≥ 3` vertices that is drawn in the plane without crossings has at most
`3n - 6` edges: the vertices are distinct points `x v`, each edge `e` is a simple curve `γ e`
between its two endpoints, and no curve meets a vertex or another curve except at common endpoints.
-/
theorem ncard_edgeSet_add_six_le_of_drawing {n : ℕ} (hn : 3 ≤ n) {G : SimpleGraph (Fin n)}
    {x : Fin n → ℂ} {γ : G.edgeSet → C(unitInterval, ℂ)} (hx : Function.Injective x)
    (hγ : ∀ e, Function.Injective (γ e) ∧ ∃ u v, e.1 = s(u, v) ∧ γ e 0 = x u ∧ γ e 1 = x v)
    (hγx : ∀ e, ∀ s ∈ Ioo 0 1, γ e s ∉ range x)
    (hγγ : ∀ e f, e ≠ f → ∀ s ∈ Ioo 0 1, ∀ s' ∈ Ioo 0 1, γ e s ≠ γ f s') :
    G.edgeSet.ncard + 6 ≤ 3 * n := by
  obtain ⟨H, D, hD, hH, hV, hE⟩ := exists_isEmbedding hx hγ hγx hγγ
  obtain ⟨cuts⟩ := hD.exists_diskCuts hH.declared
  obtain ⟨r, hr, -⟩ := cuts.exists_rotation hD hH.declared
  have hcard : H.vertices.toFinset.card = n := by
    rw [hV, List.toFinset_range, Finset.card_range]
  have h := hH.length_edges_add_six_le hr (hcard.symm ▸ hn)
  rwa [hcard, hE] at h

end Peleg1989
