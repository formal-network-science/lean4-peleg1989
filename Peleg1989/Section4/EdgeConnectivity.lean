module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Peleg1989.Section2.Spanner

/-! # Section 4: edge-connectivity and cuts of directed graphs

The edge-connectivity of a finite directed graph is the least number of arcs that leave a nonempty
proper set of vertices. For the directed Cayley graph of a finite commutative group with a
generating set `S` that does not contain `0`, it is the number of elements of `S`. The graph of
Lemma 4.1 is of this kind, with the group of the integers modulo `n`. -/

@[expose] public section

namespace Peleg1989

section Cut

variable {V : Type*}

/-- The arcs of `D` that leave the set of vertices `A`. -/
def arcCut (D : Digraph V) (A : Set V) : Set (V × V) := {a | D.Adj a.1 a.2 ∧ a.1 ∈ A ∧ a.2 ∉ A}

/-- Without the arcs that leave `A`, the vertices of `A` reach only vertices of `A`. -/
theorem mem_of_reaches_deleteArcs_arcCut {D : Digraph V} {A : Set V} {u v : V} (hu : u ∈ A)
    (h : Reaches (deleteArcs D (arcCut D A)) u v) : v ∈ A := by
  rw [reaches_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | tail _ hxy ih => exact by_contra fun hy => hxy.2 ⟨hxy.1, ih, hy⟩

/-- The edge-connectivity is at most the number of arcs that leave a nonempty proper set of
vertices. -/
theorem edgeConnectivity_le_ncard_arcCut (D : Digraph V) {A : Set V} (hA : A.Nonempty)
    (hA' : A ≠ Set.univ) : edgeConnectivity D ≤ (arcCut D A).ncard := by
  obtain ⟨u, hu⟩ := hA
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem A).1 hA'
  exact Nat.sInf_le ⟨arcCut D A, fun a ha => ha.1, rfl,
    fun h => hv (mem_of_reaches_deleteArcs_arcCut hu (h u v))⟩

/-- If at least `k` arcs leave every nonempty proper set of vertices, then the edge-connectivity is
at least `k`: when the removal of `F` leaves a directed graph in which `u` does not reach `v`, every
arc that leaves the set of the vertices reached from `u` is in `F`. -/
theorem le_edgeConnectivity [Finite V] [Nontrivial V] {D : Digraph V} {k : ℕ}
    (h : ∀ A : Set V, A.Nonempty → A ≠ Set.univ → k ≤ (arcCut D A).ncard) :
    k ≤ edgeConnectivity D := by
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne V
  refine le_csInf ⟨_, arcCut D {u₀}, fun a ha => ha.1, rfl, fun hc =>
    huv₀ (mem_of_reaches_deleteArcs_arcCut rfl (hc u₀ v₀)).symm⟩ ?_
  rintro _ ⟨F, -, rfl, hF⟩
  push Not at hF
  obtain ⟨u, v, huv⟩ := hF
  refine (h {w | Reaches (deleteArcs D F) u w} ⟨u, 0, rfl⟩
    ((Set.ne_univ_iff_exists_notMem _).2 ⟨v, huv⟩)).trans (Set.ncard_le_ncard ?_)
  rintro ⟨x, y⟩ ⟨hxy, ⟨n, hn⟩, hy⟩
  exact by_contra fun hF => hy ⟨n + 1, hn.append (hasWalk_one.2 ⟨hxy, hF⟩)⟩

end Cut

section Cayley

variable {Γ : Type*} [AddCommGroup Γ]

/-- The directed Cayley graph of a commutative group: its arcs are `u → u + s` with `s ∈ S`. -/
def cayleyDigraph (S : Set Γ) : Digraph Γ where
  Adj u v := v - u ∈ S

/-- The directed Cayley graph has `|Γ| |S|` arcs. -/
theorem ncard_arcs_cayleyDigraph (S : Set Γ) :
    (arcs (cayleyDigraph S)).ncard = Nat.card Γ * S.ncard := by
  have h : arcs (cayleyDigraph S) =
      (fun x : Γ × Γ => (x.1, x.1 + x.2)) '' (Set.univ ×ˢ S) := by
    ext ⟨u, v⟩
    constructor
    · intro huv
      exact ⟨(u, v - u), ⟨trivial, huv⟩, by simp⟩
    · rintro ⟨⟨a, s⟩, ⟨-, hs⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simpa [arcs, cayleyDigraph] using hs
  rw [h, Set.ncard_image_of_injective, Set.ncard_prod, Set.ncard_univ]
  rintro ⟨a, s⟩ ⟨b, s'⟩ he
  obtain ⟨rfl, h'⟩ : a = b ∧ a + s = b + s' := by simpa using he
  rw [add_left_cancel h']

/-- `|S|` arcs of the directed Cayley graph leave a vertex. -/
theorem ncard_arcCut_cayleyDigraph_singleton {S : Set Γ} (h0 : (0 : Γ) ∉ S) (u : Γ) :
    (arcCut (cayleyDigraph S) {u}).ncard = S.ncard := by
  have h : arcCut (cayleyDigraph S) {u} = (fun s => (u, u + s)) '' S := by
    ext ⟨x, v⟩
    constructor
    · rintro ⟨hxv, rfl, -⟩
      exact ⟨v - x, hxv, by simp⟩
    · rintro ⟨s, hs, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨by simpa [cayleyDigraph] using hs, rfl, fun hmem => h0 ?_⟩
      obtain rfl : s = 0 := by simpa using hmem
      exact hs
  rw [h, Set.ncard_image_of_injective]
  intro s s' he
  exact add_left_cancel (Prod.mk.inj he).2

open scoped Pointwise in
/-- If `S` generates the finite commutative group `Γ` and does not contain `0`, then at least `|S|`
arcs of the directed Cayley graph leave every nonempty proper subset `A` of `Γ`.

Proof: let `H` be the stabilizer of `A`, the subgroup of the `h` with `A + h = A`. It is a proper
subgroup, so that some element of `S` is not in `H`. For `s ∈ S` outside `H`, the set of the `a ∈ A`
with `a + s ∉ A` is nonempty and a union of cosets of `H`, so that it has at least `|H|` elements.
Hence at least `|H| |S \ H|` arcs leave `A`. As `0 ∉ S`,
`|S| ≤ (|H| - 1) + |S \ H| ≤ |H| |S \ H|`. -/
theorem ncard_le_ncard_arcCut_cayleyDigraph [Finite Γ] {S : Set Γ} (h0 : (0 : Γ) ∉ S)
    (hS : AddSubgroup.closure S = ⊤) {A : Set Γ} (hA : A.Nonempty) (hA' : A ≠ Set.univ) :
    S.ncard ≤ (arcCut (cayleyDigraph S) A).ncard := by
  let H : AddSubgroup Γ := AddAction.stabilizer Γ A
  have hH : ∀ {h a : Γ}, h ∈ H → (a + h ∈ A ↔ a ∈ A) := fun {h a} hh => by
    rw [add_comm]
    exact AddAction.mem_stabilizer_set.1 hh a
  -- An element outside `H` leads some element of `A` out of `A`.
  have hout : ∀ s : Γ, ∃ a, s ∉ H → a ∈ A ∧ a + s ∉ A := by
    intro s
    by_contra! hs
    refine (hs 0).1 (AddAction.mem_stabilizer_iff.2 (Set.eq_of_subset_of_ncard_le ?_
      (Set.ncard_vadd_set s A).ge))
    rintro _ ⟨a, ha, rfl⟩
    change s + a ∈ A
    rw [add_comm]
    exact (hs a).2 ha
  choose f hf using hout
  -- The arcs `f s + h → f s + h + s`, for `h ∈ H` and `s ∈ S \ H`, leave `A`.
  have hcut : (H : Set Γ).ncard * (S \ H).ncard ≤ (arcCut (cayleyDigraph S) A).ncard := by
    rw [← Set.ncard_prod]
    refine Set.ncard_le_ncard_of_injOn (fun x => (f x.2 + x.1, f x.2 + x.1 + x.2)) ?_ ?_
    · rintro ⟨h, s⟩ ⟨hh, hs, hsH⟩
      obtain ⟨h₁, h₂⟩ := hf s hsH
      refine ⟨by simpa [cayleyDigraph] using hs, (hH hh).2 h₁, fun h₃ => h₂ ?_⟩
      rw [add_right_comm] at h₃
      exact (hH hh).1 h₃
    · rintro ⟨h, s⟩ - ⟨h', s'⟩ - he
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj he
      dsimp only at h₁ h₂
      rw [h₁] at h₂
      obtain rfl := add_left_cancel h₂
      rw [add_left_cancel h₁]
  have hsub : (S ∩ H).ncard < (H : Set Γ).ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_right, fun h => h0 (h H.zero_mem).1⟩
  have hdiff : 0 < (S \ H).ncard := by
    rw [Set.ncard_pos]
    by_contra! hemp
    have htop : H = ⊤ :=
      top_le_iff.1 (hS ▸ (AddSubgroup.closure_le H).2 (Set.sdiff_eq_empty.1 hemp))
    obtain ⟨a, ha⟩ := hA
    refine hA' (Set.eq_univ_of_forall fun b => ?_)
    have := (hH (h := b - a) (a := a) (htop ▸ AddSubgroup.mem_top _)).2 ha
    rwa [add_sub_cancel] at this
  have hsum := Set.ncard_inter_add_ncard_sdiff_eq_ncard S (H : Set Γ)
  nlinarith

/-- The edge-connectivity of the directed Cayley graph of a finite commutative group is the number
of its generators, when they generate the group and `0` is not one of them. -/
theorem edgeConnectivity_cayleyDigraph [Finite Γ] [Nontrivial Γ] {S : Set Γ} (h0 : (0 : Γ) ∉ S)
    (hS : AddSubgroup.closure S = ⊤) : edgeConnectivity (cayleyDigraph S) = S.ncard := by
  refine le_antisymm ?_ (le_edgeConnectivity fun A hA hA' =>
    ncard_le_ncard_arcCut_cayleyDigraph h0 hS hA hA')
  rw [← ncard_arcCut_cayleyDigraph_singleton h0 0]
  exact edgeConnectivity_le_ncard_arcCut _ (Set.singleton_nonempty 0) (Set.singleton_ne_univ 0)

end Cayley

end Peleg1989
