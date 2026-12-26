module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Relation
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Computability.Encoding.Basic
public import Cslib.Foundations.Data.Nat.PolynomialBound

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Peleg1989/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, CSLib (for polynomial time
on multi-tape Turing machines), and nothing from this project, from `NetworkScience` or from any
other repository of the collection. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Peleg1989

/-! ### Spanners -/

section Spanners

variable {V : Type*}

/-- `G'` is a `t`-spanner of `G`: a subgraph with the same vertices such that
`dist(u, v, G') / dist(u, v, G) ≤ t` for all vertices `u`, `v`. The paper defines spanners of
connected graphs; in a disconnected graph the condition is asked of the vertices joined by a path of
`G`, so that `G'` spans each component. -/
def IsSpanner (G G' : SimpleGraph V) (t : ℝ) : Prop :=
  G' ≤ G ∧ ∀ u v, G.Reachable u v → G'.Reachable u v ∧ (G'.dist u v : ℝ) ≤ t * G.dist u v

/-- A directed walk of `n` arcs of `D` leads from `u` to `v`. -/
def HasWalk (D : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w, D.Adj u w ∧ HasWalk D n w v

/-- A directed path of `D` leads from `u` to `v`. -/
def Reaches (D : Digraph V) (u v : V) : Prop := ∃ n, HasWalk D n u v

/-- The distance from `u` to `v` in the directed graph `D`: the least number of arcs of a directed
walk from `u` to `v` (and `0` when there is none). -/
noncomputable def ddist (D : Digraph V) (u v : V) : ℕ := sInf {n | HasWalk D n u v}

/-- `D'` is a `t`-spanner of the directed graph `D`: a subgraph with the same vertices such that
`dist(u, v, D') / dist(u, v, D) ≤ t` whenever a directed path of `D` leads from `u` to `v`. -/
def IsDirectedSpanner (D D' : Digraph V) (t : ℝ) : Prop :=
  D' ≤ D ∧ ∀ u v, Reaches D u v → Reaches D' u v ∧ (ddist D' u v : ℝ) ≤ t * ddist D u v

/-- The arcs of a directed graph. -/
def arcs (D : Digraph V) : Set (V × V) := {a | D.Adj a.1 a.2}

/-- The directed graph `D` without the arcs of `F`. -/
def deleteArcs (D : Digraph V) (F : Set (V × V)) : Digraph V where
  Adj u v := D.Adj u v ∧ (u, v) ∉ F

/-- The (strong) edge-connectivity of a finite directed graph: the least number of arcs whose removal
leaves a directed graph that is not strongly connected. -/
noncomputable def edgeConnectivity (D : Digraph V) : ℕ :=
  sInf {k | ∃ F ⊆ arcs D, F.ncard = k ∧ ¬ ∀ u v, Reaches (deleteArcs D F) u v}

end Spanners

/-! ### Classes of graphs -/

section Graphs

variable {V : Type*}

/-- A graph is chordal if it contains no induced cycle of length greater than 3. -/
def IsChordal (G : SimpleGraph V) : Prop :=
  ∀ n, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g G)

/-- A graph is split if its vertices can be partitioned into two sets `X` and `Y` such that `X`
induces a clique and `Y` is an independent set. -/
def IsSplit (G : SimpleGraph V) : Prop :=
  ∃ X Y : Set V, IsCompl X Y ∧ G.IsClique X ∧ G.IsIndepSet Y

/-- The `d`-dimensional cube: its vertices are the binary words of length `d`, and two words are
adjacent when they differ in exactly one position. -/
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun x h => by simp at h⟩

end Graphs

/-! ### Polynomial time and NP-completeness -/

section Complexity

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `f` is computable in polynomial time: a multi-tape Turing machine with a binary alphabet and
finitely many states computes `encOut (f a)` from `encIn a` within time and space bounded by
polynomially bounded functions of the length of `encIn a`. -/
def PolyTime {α β : Type} (f : α → β) (encIn : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f encIn encOut t s

/-- The problems with polynomial-time verifiers: `a ∈ A` exactly when some certificate of length
`p (enc a).length` is accepted. -/
def NP {α : Type} (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool), PolyTime V (encProd enc encBits) encBool ∧
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true}

/-- `A` reduces to `B` in polynomial time. -/
def PolyTimeReducible {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) (A : Set α)
    (B : Set β) : Prop :=
  ∃ f : α → β, PolyTime f encA encB ∧ ∀ a, a ∈ A ↔ f a ∈ B

/-- `B` is NP-complete: it is in NP, and every problem of NP, with any encoding of its instances,
reduces to `B` in polynomial time. -/
def NPComplete {β : Type} (encB : β ↪ List Bool) (B : Set β) : Prop :=
  B ∈ NP encB ∧ ∀ ⦃α : Type⦄ (enc : α ↪ List Bool) (A : Set α), A ∈ NP enc →
    PolyTimeReducible enc encB A B

/-- The data of a graph: the list of its vertices and the list of its edges. -/
abbrev GraphData : Type := List ℕ × List (ℕ × ℕ)

/-- The simple graph with the vertices listed in `x.1` and the edges listed in `x.2`: two distinct
vertices are adjacent when `x.2` lists their pair, in either order. Repetitions, loops and pairs
with an unlisted vertex change nothing. -/
def graph (x : GraphData) : SimpleGraph {v // v ∈ x.1} :=
  SimpleGraph.fromRel fun u v => (u.val, v.val) ∈ x.2

/-- The directed graph with the vertices listed in `x.1` and the arcs listed in `x.2`, without
loops. -/
def digraph (x : GraphData) : Digraph {v // v ∈ x.1} where
  Adj u v := u ≠ v ∧ (u.val, v.val) ∈ x.2

/-- A list of pairs of numbers is encoded with all numbers in binary. -/
def encEdges : List (ℕ × ℕ) ↪ List Bool := encList (encProd encNat encNat)

/-- A graph is encoded as the list of its vertices and the list of its edges, in binary. -/
def encGraph : GraphData ↪ List Bool := encProd (encList encNat) encEdges

/-- An instance of the spanner problem is a graph with the integers `t` and `m`, in binary. -/
def encInstance : GraphData × ℕ × ℕ ↪ List Bool := encProd encGraph (encProd encNat encNat)

/-- The spanner problem of Theorem 2.2: the graphs `G` and the integers `t, m ≥ 1` such that `G` has
a `t`-spanner with `m` or fewer edges. -/
def SpannerProblem : Set (GraphData × ℕ × ℕ) :=
  {x | 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
    ∃ G', IsSpanner (graph x.1) G' x.2.1 ∧ G'.edgeSet.ncard ≤ x.2.2}

/-- The spanner problem for directed graphs. -/
def DirectedSpannerProblem : Set (GraphData × ℕ × ℕ) :=
  {x | 1 ≤ x.2.1 ∧ 1 ≤ x.2.2 ∧
    ∃ D', IsDirectedSpanner (digraph x.1) D' x.2.1 ∧ (arcs D').ncard ≤ x.2.2}

end Complexity

end Peleg1989

-- END SHARED DEFINITIONS
