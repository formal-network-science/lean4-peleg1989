module

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Peleg1989.External.PelegUllman1987.Hypercube
public import Peleg1989.Section2.LowerBound

/-! # Section 2: families of graphs with optimal spanners

The claims made in the running text between Theorem 2.9 and Lemma 2.10, with Lemma 2.10. Planar
graphs are in `Peleg1989.Section2.Planar`. -/

@[expose] public section

namespace Peleg1989

/-- A family of graphs: a set of graphs, each on the vertices `0, …, n - 1` for some `n`. -/
abbrev Family : Type := Set (Σ n : ℕ, SimpleGraph (Fin n))

/-- A family `𝒢` of graphs is said to have an optimal spanner if for every `n`-vertex graph
`G ∈ 𝒢` there is an `O(1)`-spanner with `O(n)` edges. -/
def HasOptimalSpanner (F : Family) : Prop :=
  ∃ t C : ℝ, ∀ G ∈ F, ∃ G', IsSpanner G.2 G' t ∧ (G'.edgeSet.ncard : ℝ) ≤ C * G.1

/-- The graphs with `O(|V|)` edges, with the constant `C`. -/
def linearFamily (C : ℝ) : Family := {G | (G.2.edgeSet.ncard : ℝ) ≤ C * G.1}

/-- **Section 2, sparse classes** (`text:2-sparse`). Every class of graphs with `O(|V|)` edges has
an optimal spanner, as in such a class each graph `G` can be taken as its own 1-spanner. -/
theorem hasOptimalSpanner_of_linear {F : Family} {C : ℝ} (hF : F ⊆ linearFamily C) :
    (∀ G ∈ F, IsSpanner G.2 G.2 1) ∧ HasOptimalSpanner F := by
  sorry

/-- **Section 2, bounded degree** (`text:2-degree`). The graphs whose degrees are at most `Δ` have
at most `(Δ / 2) |V|` edges. -/
theorem boundedDegree_subset (Δ : ℕ) :
    {G : Σ n : ℕ, SimpleGraph (Fin n) | ∀ v, (G.2.neighborSet v).ncard ≤ Δ} ⊆
      linearFamily (Δ / 2) := by
  sorry

/-- The family of the graphs isomorphic to one of the graphs `H i`. -/
def familyOf {ι : Type*} {W : ι → Type*} (H : ∀ i, SimpleGraph (W i)) : Family :=
  {G | ∃ i, Nonempty (G.2 ≃g H i)}

/-- The butterfly of dimension `d`: its vertices are the pairs of a level `0, …, d` and a binary
word of length `d`, and the vertex `(i, w)` is joined to `(i + 1, w)` and to `(i + 1, w')`, where
`w'` differs from `w` in the position `i` only. -/
def butterfly (d : ℕ) : SimpleGraph (Fin (d + 1) × (Fin d → Bool)) :=
  SimpleGraph.fromRel fun a b => ∃ i : Fin d, a.1 = i.castSucc ∧ b.1 = i.succ ∧
    (b.2 = a.2 ∨ b.2 = Function.update a.2 i (!a.2 i))

/-- The cube-connected cycles of dimension `d`: each vertex `w` of the `d`-dimensional cube is
replaced by a cycle of vertices `(i, w)`, and `(i, w)` is joined to `(i, w')`, where `w'` differs from
`w` in the position `i` only. -/
def cubeConnectedCycles (d : ℕ) : SimpleGraph (Fin d × (Fin d → Bool)) :=
  SimpleGraph.fromRel fun a b => ((SimpleGraph.cycleGraph d).Adj a.1 b.1 ∧ b.2 = a.2) ∨
    (b.1 = a.1 ∧ b.2 = Function.update a.2 a.1 (!a.2 a.1))

/-- **Section 2, communication networks** (`text:2-networks`). The rings, the meshes, the trees, the
butterflies and the cube-connected cycles are classes of graphs with `O(|V|)` edges. -/
theorem networks_subset :
    familyOf SimpleGraph.cycleGraph ⊆ linearFamily 1 ∧
    familyOf (fun p : ℕ × ℕ => SimpleGraph.pathGraph p.1 □ SimpleGraph.pathGraph p.2) ⊆
      linearFamily 2 ∧
    {G : Σ n : ℕ, SimpleGraph (Fin n) | G.2.IsTree} ⊆ linearFamily 1 ∧
    familyOf butterfly ⊆ linearFamily 2 ∧
    familyOf cubeConnectedCycles ⊆ linearFamily (3 / 2) := by
  sorry

/-- `T` is a shortest-paths tree of `G` rooted at `r`. -/
def IsShortestPathsTree {V : Type*} (G T : SimpleGraph V) (r : V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ ∀ v, T.dist r v = G.dist r v

/-- **Section 2, bounded diameter** (`text:2-diameter`). For the graphs of diameter at most `D`, any
rooted shortest-paths tree is an optimal spanner: each vertex is the root of one, and each of them is
a `2D`-spanner with `n - 1` edges. -/
theorem boundedDiameter {n D : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hD : ∀ u v, G.dist u v ≤ D) (r : Fin n) :
    (∃ T, IsShortestPathsTree G T r) ∧
      ∀ T, IsShortestPathsTree G T r → IsSpanner G T (2 * D) ∧ T.edgeSet.ncard = n - 1 := by
  sorry

/-- The connected graphs of diameter at most `D` have an optimal spanner. -/
theorem hasOptimalSpanner_boundedDiameter (D : ℕ) :
    HasOptimalSpanner {G | G.2.Connected ∧ ∀ u v, G.2.dist u v ≤ D} := by
  sorry

/-! ### Hypercubes -/

/-- **Section 2, the girth of the cube** (`text:2-cube-girth`). The `d`-dimensional cube has girth 4,
for `d ≥ 2`. -/
theorem egirth_cube {d : ℕ} (hd : 2 ≤ d) : (cube d).egirth = 4 := by
  sorry

/-- The `d`-dimensional cube has `d 2^{d - 1}` edges. -/
theorem ncard_edgeSet_cube (d : ℕ) : 2 * (cube d).edgeSet.ncard = d * 2 ^ d := by
  sorry

/-- **Section 2, 2-spanners of the cube** (`text:2-cube-spanner`). By Lemma 2.8 the cube does not
have a sparse 2-spanner: its only 2-spanner is itself, which does not have `O(2^d)` edges. -/
theorem cube_two_spanner :
    (∀ d G', IsSpanner (cube d) G' 2 ↔ G' = cube d) ∧
      ¬ ∃ C : ℝ, ∀ d, ∃ G', IsSpanner (cube d) G' 2 ∧ (G'.edgeSet.ncard : ℝ) ≤ C * 2 ^ d := by
  sorry

/-- **Lemma 2.10** (`lem:2.10`). For every `d ≥ 0` the `d`-dimensional cube has a 3-spanner with
fewer than `7 · 2^d` edges. -/
theorem lemma2_10 (d : ℕ) : ∃ G', IsSpanner (cube d) G' 3 ∧ G'.edgeSet.ncard < 7 * 2 ^ d :=
  External.PelegUllman1987.exists_spanner_cube d

/-- **Section 2, the hypercubes** (`text:2-cubes`). Optimal spanners do exist for the
hypercubes. -/
theorem hasOptimalSpanner_cube : HasOptimalSpanner (familyOf cube) := by
  sorry

end Peleg1989
