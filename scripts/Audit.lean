module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Peleg1989/`, the
-- paper's Solution in `palomar/`, and the modules of the libraries this repository requires (of
-- CSLib Frontier and CSLib, those that this repository reaches), but no Challenge, which holds a
-- copy of the paper's definitions under the library's names. Generate the lines of this repository
-- with
--   { find Peleg1989 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciReduction
import all CslibFrontier.Algorithms.Lean.CDCL.Assign
import all CslibFrontier.Algorithms.Lean.CDCL.Exec
import all CslibFrontier.Algorithms.Lean.CDCL.Heap
import all CslibFrontier.Algorithms.Lean.CDCL.Luby
import all CslibFrontier.Algorithms.Lean.CDCL.Minimize
import all CslibFrontier.Algorithms.Lean.CDCL.Phase
import all CslibFrontier.Algorithms.Lean.CDCL.System
import all CslibFrontier.Algorithms.Lean.CDCL.VSIDS
import all CslibFrontier.Algorithms.Lean.CDCL.Watch
import all CslibFrontier.Algorithms.Lean.CDCL.Watched
import all CslibFrontier.Algorithms.Lean.DPLL
import all CslibFrontier.Algorithms.WordRAM.ClauseCode
import all CslibFrontier.Computability.Complexity.AcceptCount
import all CslibFrontier.Computability.Complexity.Classes.NP
import all CslibFrontier.Computability.Complexity.Classes.NP.Closure
import all CslibFrontier.Computability.Complexity.Classes.NP.Witness
import all CslibFrontier.Computability.Complexity.Classes.Oracle
import all CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import all CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import all CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import all CslibFrontier.Computability.Complexity.Classes.Oracle.QueryBit
import all CslibFrontier.Computability.Complexity.Classes.P
import all CslibFrontier.Computability.Complexity.Classes.SharpP
import all CslibFrontier.Computability.Complexity.Classes.SharpP.Closure
import all CslibFrontier.Computability.Complexity.Classes.SharpP.Combinators
import all CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle
import all CslibFrontier.Computability.Complexity.Classes.SharpP.Oracle.Closure
import all CslibFrontier.Computability.Complexity.Classes.TruncatedVerifier
import all CslibFrontier.Computability.Complexity.CookLevin.Clauses
import all CslibFrontier.Computability.Complexity.CookLevin.Completeness
import all CslibFrontier.Computability.Complexity.CookLevin.Correctness
import all CslibFrontier.Computability.Complexity.CookLevin.Encoding
import all CslibFrontier.Computability.Complexity.CookLevin.Parameters
import all CslibFrontier.Computability.Complexity.CookLevin.PolyTime
import all CslibFrontier.Computability.Complexity.CookLevin.Reduction
import all CslibFrontier.Computability.Complexity.CookLevin.Tableau
import all CslibFrontier.Computability.Complexity.Problems.Graph
import all CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.Loop
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.FromPolygonal
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
import all CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import all CslibFrontier.Computability.Complexity.Problems.Graph.Dart
import all CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Bouquet
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColors
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.FaceColorsRayParity
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Germs
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Neighborhood
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Restoration
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationContacts
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationEdges
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationEmbedding
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationGerms
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationOrder
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationParameters
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationRoutes
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RestorationSimplicity
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Restriction
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SegmentArrangement
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SplitLayout
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SplitOrder
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSectors
import all CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.TopologicalSupport
import all CslibFrontier.Computability.Complexity.Problems.Graph.Ports
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.ComponentCounts
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Components
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CornerInsertion
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpace
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.CycleSpaceConverse
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Differences
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Dual
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContraction
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeContractionGenus
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletion
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionGenus
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.EdgeDeletionParity
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceCounts
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FaceDartColors
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FacePotential
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.FiberOrder
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntersectionParity
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Lifting
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.PermutationCycles
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Bouquet
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.BouquetOrder
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Converse
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.EdgeTransport
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Equivalence
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Forward
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Restoration
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Sectors
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.SplitBlocks
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.SplitIntervals
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.SplitUnchanged
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Relabel
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Transport
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexFibers
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMerge
import all CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.VertexMergeGenus
import all CslibFrontier.Computability.Complexity.Problems.SAT
import all CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import all CslibFrontier.Computability.Complexity.Reduction
import all CslibFrontier.Computability.Complexity.Reduction.ManyOne
import all CslibFrontier.Computability.DecisionTree.Basic
import all CslibFrontier.Computability.DecisionTree.Leaves
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Append
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Comp
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.CopyWord
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Id
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Ite
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhileLayout
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Reverse
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.StreamFold
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TakeDropUnary
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.TidyZeroSpace
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer.Copy
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.ZipTransducer
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Lists
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Pi
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigOLe
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Bounds
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Primitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Sum
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Fold
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.FunProp
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Nondeterministic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Configuration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryPair
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Choose
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Factorial
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.OutputLength
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Tape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Window
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Primitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Streaming
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Configuration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Deterministic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Capabilities
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Configuration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Index
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Arithmetic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Division
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Padding
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Tape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.WordEquality
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Feature
import all CslibFrontier.Computability.Machines.Turing.MultiTape.FiniteConfiguration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable.Defs
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Reduction
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryCounter
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryNormalization
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySubtraction
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BitListCodec
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.CodecWordMachines
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ConditionalMachine
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderWordMachines
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeClosure
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeComposition
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeLifts
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeOptionPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreePrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DegreeUnaryPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FoldCompiler
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FrameMachines
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.FramedCallback
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelAppend
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIte
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelOnWords
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelReverse
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTakeDropUnary
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZeroSpace
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelZipTransducer
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OOptionPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OneWorkTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Iteration
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryDivision
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPower
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeFinitePrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListBinaryLookup
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePiPrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.TotalComputability
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.UnaryMachines
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordMachines
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.WordPredicates
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Composition
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Equivalence
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.ExtendTapes
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Finite
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Halting
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.InputFromTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Loop
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.OutputPrefix
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.OutputToTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Program
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Sequential
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Simulation
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Space
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.WorkCursor
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Map
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Nondeterministic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.OutView
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Branch
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ClearShadowed
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Cursor
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapesView
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.MarkWork
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OnWords
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.PrepareInput
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.ReadInput
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.RunsBetween
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.SelectTapes
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Shadow
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Run
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.TransformsWords
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileCond
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WhileInput
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import all CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.AcceptCount
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Closed
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Composition.ExpectedTime
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExpectedTime
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExtendTapes
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.HaltedReplay
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.InputFromTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IterateWhile
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop.ExpectedTime
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Loop.Space
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.OutputToTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryTake
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Deterministic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.Simulation
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.RunsWords
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Sequential.CoinTape
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Tidy.Redirect
import all CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds
import all CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Degree
import all CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial
import all CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import all CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Init
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Space
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Tactic.Step.Init
import all CslibFrontier.Computability.Machines.Turing.MultiTape.TapeLemmas
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Basic
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import all CslibFrontier.Computability.PolyTime.Graph.RotationSystem
import all CslibFrontier.Computability.Probabilistic.Oracle
import all CslibFrontier.Computability.Probabilistic.Oracle.Composition
import all CslibFrontier.Computability.Probabilistic.Oracle.Normalization
import all CslibFrontier.Computability.Probabilistic.PPT
import all CslibFrontier.Computability.Reduction.ManyOne
import all CslibFrontier.Foundations.Algebra.BigOperators.Fin
import all CslibFrontier.Foundations.Analysis.Berge
import all CslibFrontier.Foundations.Analysis.Brouwer
import all CslibFrontier.Foundations.Analysis.Brouwer.Simplex
import all CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
import all CslibFrontier.Foundations.Analysis.Kakutani
import all CslibFrontier.Foundations.Combinatorics.FiniteCover.Basic
import all CslibFrontier.Foundations.Combinatorics.MajorityVote
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Chordal
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import all CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn
import all CslibFrontier.Foundations.Control.Monad.IsMonadHom.StateT
import all CslibFrontier.Foundations.Data.Array.SetGrow
import all CslibFrontier.Foundations.Data.BiTape
import all CslibFrontier.Foundations.Data.BitString.Basic
import all CslibFrontier.Foundations.Data.BitString.Binary
import all CslibFrontier.Foundations.Data.BitString.Block
import all CslibFrontier.Foundations.Data.BitString.Counter
import all CslibFrontier.Foundations.Data.BitString.Enumeration
import all CslibFrontier.Foundations.Data.BitString.List
import all CslibFrontier.Foundations.Data.BitString.List.Binary
import all CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import all CslibFrontier.Foundations.Data.BitString.List.Operations
import all CslibFrontier.Foundations.Data.BitString.List.Single
import all CslibFrontier.Foundations.Data.BitString.Neg
import all CslibFrontier.Foundations.Data.BitString.Parity
import all CslibFrontier.Foundations.Data.BitString.Sign
import all CslibFrontier.Foundations.Data.BitString.Threshold
import all CslibFrontier.Foundations.Data.BitString.Weight
import all CslibFrontier.Foundations.Data.BitString.WeightedEnumeration
import all CslibFrontier.Foundations.Data.BitString.WordCount
import all CslibFrontier.Foundations.Data.BitString.ZModTwo
import all CslibFrontier.Foundations.Data.ENat.IInf
import all CslibFrontier.Foundations.Data.Fin.Embedding
import all CslibFrontier.Foundations.Data.Fin.Tuple
import all CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import all CslibFrontier.Foundations.Data.Finset.Expect
import all CslibFrontier.Foundations.Data.Finset.Involution
import all CslibFrontier.Foundations.Data.Hamming
import all CslibFrontier.Foundations.Data.List.Append
import all CslibFrontier.Foundations.Data.List.Counting
import all CslibFrontier.Foundations.Data.List.CourseOfValues
import all CslibFrontier.Foundations.Data.List.EraseDups
import all CslibFrontier.Foundations.Data.List.EraseDupsBy
import all CslibFrontier.Foundations.Data.List.Flatten
import all CslibFrontier.Foundations.Data.List.Fold
import all CslibFrontier.Foundations.Data.List.FoldMax
import all CslibFrontier.Foundations.Data.List.Lookup
import all CslibFrontier.Foundations.Data.List.MaskSelect
import all CslibFrontier.Foundations.Data.List.OfFnPositions
import all CslibFrontier.Foundations.Data.List.SelectDistinct
import all CslibFrontier.Foundations.Data.List.SortBy
import all CslibFrontier.Foundations.Data.List.TakeQuantifiers
import all CslibFrontier.Foundations.Data.Nat.BinarySize
import all CslibFrontier.Foundations.Data.Nat.Bits
import all CslibFrontier.Foundations.Data.Nat.Doubling
import all CslibFrontier.Foundations.Data.Nat.Log
import all CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import all CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
import all CslibFrontier.Foundations.Data.Nat.Power
import all CslibFrontier.Foundations.Data.StackTape
import all CslibFrontier.Foundations.Geometry.ArcHomotopy
import all CslibFrontier.Foundations.Geometry.ComplementLogarithm
import all CslibFrontier.Foundations.Geometry.FiniteLineAvoidance
import all CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import all CslibFrontier.Foundations.Geometry.Polygonal.AttachmentParameters
import all CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import all CslibFrontier.Foundations.Geometry.Polygonal.CircleConnector
import all CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import all CslibFrontier.Foundations.Geometry.Polygonal.ComplexMul
import all CslibFrontier.Foundations.Geometry.Polygonal.Concatenate
import all CslibFrontier.Foundations.Geometry.Polygonal.CutGerms
import all CslibFrontier.Foundations.Geometry.Polygonal.FiniteAngleOrder
import all CslibFrontier.Foundations.Geometry.Polygonal.Germs
import all CslibFrontier.Foundations.Geometry.Polygonal.Join
import all CslibFrontier.Foundations.Geometry.Polygonal.LineEnds
import all CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitFan
import all CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitOrder
import all CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitRestriction
import all CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
import all CslibFrontier.Foundations.Geometry.Polygonal.Noncrossing
import all CslibFrontier.Foundations.Geometry.Polygonal.NoncrossingOrder
import all CslibFrontier.Foundations.Geometry.Polygonal.RayOrder
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParity
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParityColors
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParityDirection
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParityEven
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParityGerms
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParityIntersections
import all CslibFrontier.Foundations.Geometry.Polygonal.RayParityTransport
import all CslibFrontier.Foundations.Geometry.Polygonal.Reverse
import all CslibFrontier.Foundations.Geometry.Polygonal.Route
import all CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import all CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
import all CslibFrontier.Foundations.Geometry.Polygonal.RouteParity
import all CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import all CslibFrontier.Foundations.Geometry.Polygonal.SampledRoute
import all CslibFrontier.Foundations.Geometry.Polygonal.Segment
import all CslibFrontier.Foundations.Geometry.Polygonal.SegmentRays
import all CslibFrontier.Foundations.Geometry.Polygonal.SimpleReplacement
import all CslibFrontier.Foundations.Geometry.Polygonal.Translation
import all CslibFrontier.Foundations.Geometry.PuncturedPaths
import all CslibFrontier.Foundations.Geometry.SegmentSign
import all CslibFrontier.Foundations.GroupTheory.Perm.CycleSurgery
import all CslibFrontier.Foundations.GroupTheory.Perm.Doubled
import all CslibFrontier.Foundations.GroupTheory.Perm.Fin
import all CslibFrontier.Foundations.GroupTheory.Perm.InsertAfter
import all CslibFrontier.Foundations.GroupTheory.Perm.InvariantPredicate
import all CslibFrontier.Foundations.GroupTheory.Perm.RemoveNoneExtension
import all CslibFrontier.Foundations.GroupTheory.Perm.RemoveTwo
import all CslibFrontier.Foundations.GroupTheory.Perm.SelectedOrbits
import all CslibFrontier.Foundations.LinearAlgebra.Matrix.EndpointIncidence
import all CslibFrontier.Foundations.Topology.ClosedBallSeparation
import all CslibFrontier.Foundations.Topology.FirstContact
import all CslibFrontier.Foundations.Topology.Path
import all CslibFrontier.Foundations.Topology.PathHomotopy
import all CslibFrontier.Foundations.Topology.RelativeComponents
import all CslibFrontier.Init
import all CslibFrontier.Languages.Probabilistic.Basic
import all CslibFrontier.Languages.Probabilistic.Iteration
import all CslibFrontier.Languages.Probabilistic.Norm
import all CslibFrontier.Languages.Probabilistic.Norm.Init
import all CslibFrontier.Languages.Probabilistic.Oracle
import all CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import all CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import all CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm.Init
import all CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import all CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import all CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import all CslibFrontier.Languages.Probabilistic.Oracle.Support
import all CslibFrontier.Languages.Probabilistic.Oracle.Transcript
import all CslibFrontier.Languages.Probabilistic.QueriesWith
import all CslibFrontier.Languages.Probabilistic.QueryCount
import all CslibFrontier.Languages.Probabilistic.Semantics
import all CslibFrontier.Languages.Probabilistic.Simulation
import all CslibFrontier.Languages.Probabilistic.Sum
import all CslibFrontier.Languages.Probabilistic.Sum.Lift
import all CslibFrontier.Languages.Probabilistic.Transcript
import all CslibFrontier.Logics.Propositional.CNF
import all CslibFrontier.Logics.Propositional.CNF.Compact
import all CslibFrontier.Logics.Propositional.CNF.DenseRenaming
import all CslibFrontier.Logics.Propositional.CNF.Encoding
import all CslibFrontier.Logics.Propositional.CNF.Eval
import all CslibFrontier.Logics.Propositional.CNF.ExactlyOne
import all CslibFrontier.Logics.Propositional.CNF.LRAT
import all CslibFrontier.Logics.Propositional.CNF.LRATKernel
import all CslibFrontier.Logics.Propositional.CNF.LRATRat
import all CslibFrontier.Logics.Propositional.CNF.LRATRelabel
import all CslibFrontier.Logics.Propositional.CNF.LRATTrim
import all CslibFrontier.Logics.Propositional.CNF.ModelCount
import all CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import all CslibFrontier.Logics.Propositional.CNF.ModelCount.Relabel
import all CslibFrontier.Logics.Propositional.CNF.PolyTime
import all CslibFrontier.Logics.Propositional.CNF.Restrict
import all CslibFrontier.Logics.Propositional.CNF.Tautology
import all CslibFrontier.Logics.Propositional.CNF.UnitPropagation
import all CslibFrontier.Logics.Propositional.DNF
import all CslibFrontier.Logics.Propositional.LineProof
import all CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF
import all CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF.Numbered
import all CslibFrontier.Logics.Propositional.PlaistedGreenbaumCNF.Refutation
import all CslibFrontier.Logics.Propositional.Resolution
import all CslibFrontier.Logics.Propositional.Resolution.LRAT
import all CslibFrontier.Logics.Propositional.Resolution.LRATLog
import all CslibFrontier.Logics.Propositional.Resolution.Proof
import all CslibFrontier.Logics.Propositional.Resolution.Restrict
import all CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import all CslibFrontier.Logics.Propositional.Resolution.TreeLike
import all CslibFrontier.Logics.Propositional.Semantics
import all CslibFrontier.Logics.Propositional.TseitinCNF
import all CslibFrontier.Probability.BitString
import all CslibFrontier.Probability.PMF
import all CslibFrontier.Probability.PMF.Bind
import all CslibFrontier.Probability.PMF.Bool
import all CslibFrontier.Probability.PMF.Event
import all CslibFrontier.Probability.PMF.EventBind
import all CslibFrontier.Probability.PMF.Expect
import all CslibFrontier.Probability.PMF.Finiteness
import all CslibFrontier.Probability.PMF.Map
import all CslibFrontier.Probability.PMF.Support
import all CslibFrontier.Probability.PMF.SupportTsum
import all CslibFrontier.Probability.PMF.TotalProbability
import all CslibFrontier.Probability.PMF.Uniform
import all CslibFrontier.Tactic.CertificatePreparation
import all CslibFrontier.Tactic.ENNRealToReal
import all CslibFrontier.Tactic.ENNRealToReal.Init
import all CslibFrontier.Tactic.EncLen
import all CslibFrontier.Tactic.FailureNote
import all CslibFrontier.Tactic.FinIndex
import all CslibFrontier.Tactic.FinIndex.Init
import all CslibFrontier.Tactic.FinsetCard
import all CslibFrontier.Tactic.LRATTauto
import all CslibFrontier.Tactic.LinarithCast
import all CslibFrontier.Tactic.LogSpace.Init
import all CslibFrontier.Tactic.PolyTime
import all CslibFrontier.Tactic.PolyTime.Init
import all CslibFrontier.Tactic.SuppCases
import all CslibFrontier.Tactic.SuppCases.Init
import all Cslib.Computability.Encoding.Basic
import all Cslib.Computability.Encoding.Delimit
import all Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import all Cslib.Computability.Machines.Turing.MultiTape.Combinators.Id
import all Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import all Cslib.Computability.Machines.Turing.MultiTape.Configuration
import all Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import all Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ClearWork
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ForwardWork
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.OutputToTape
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RepeatUntilBlank
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindInput
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.RewindWork
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Defs
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.TransformsTapes
import all Cslib.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import all Cslib.Computability.Machines.Turing.MultiTape.Space
import all Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import all Cslib.Foundations.Control.Monad.IsMonadHom
import all Cslib.Foundations.Control.Monad.IsMonadHom.List
import all Cslib.Foundations.Data.BiTape
import all Cslib.Foundations.Data.BitString
import all Cslib.Foundations.Data.Fin.Tuple
import all Cslib.Foundations.Data.Nat.PolynomialBound
import all Cslib.Foundations.Data.PFunctor.Basic
import all Cslib.Foundations.Data.PFunctor.Free
import all Cslib.Foundations.Data.PFunctor.Free.Fold
import all Cslib.Foundations.Data.Polynomial.Monotone
import all Cslib.Foundations.Data.StackTape
import all Cslib.Foundations.Lint.Basic
import all Cslib.Foundations.Logic.InferenceSystem.Defs
import all Cslib.Foundations.Logic.Operators
import all Cslib.Init
import all Cslib.Logics.Propositional.Defs
import all Cslib.Probability.PMF
import all Cslib.Tactic.GrindAttrs
import all Cslib.Tactic.Membership
import all Peleg1989.Basic.Adjacency
import all Peleg1989.Basic.Chordal.CliqueTree
import all Peleg1989.Basic.Chordal.Cycle
import all Peleg1989.Basic.Chordal.Defs
import all Peleg1989.Basic.Chordal.Frontier
import all Peleg1989.Basic.Chordal.MaxClique
import all Peleg1989.Basic.Chordal.Simplicial
import all Peleg1989.Basic.Chordal.Tree
import all Peleg1989.Basic.ClusterPartition
import all Peleg1989.Basic.Combinatorics.DegreeSum
import all Peleg1989.Basic.Combinatorics.RankedTree
import all Peleg1989.Basic.Combinatorics.ShortestPathTree
import all Peleg1989.Basic.Cube
import all Peleg1989.Basic.InformationTheory.HammingCode
import all Peleg1989.Basic.LargeGirth
import all Peleg1989.Basic.PlaneDrawing
import all Peleg1989.Basic.PolyTime
import all Peleg1989.Basic.RootedTree
import all Peleg1989.Basic.SimpleRotation
import all Peleg1989.Defs
import all Peleg1989.External.Awerbuch1985.Partition
import all Peleg1989.External.Bollobas1978.Girth
import all Peleg1989.External.GareyJohnson1979.EdgeDominatingSet
import all Peleg1989.External.Gavril1974.CliqueTree
import all Peleg1989.External.Gilbert1984.Separator
import all Peleg1989.External.Golumbic1980.Chordal
import all Peleg1989.External.PelegUllman1987.Hypercube
import all Peleg1989.Section2.Algorithm
import all Peleg1989.Section2.Algorithm.Ball
import all Peleg1989.Section2.Algorithm.BallGrowing
import all Peleg1989.Section2.Algorithm.Clusters
import all Peleg1989.Section2.Algorithm.Correctness
import all Peleg1989.Section2.Algorithm.PolyTime
import all Peleg1989.Section2.Algorithm.RatioTest
import all Peleg1989.Section2.Families
import all Peleg1989.Section2.LowerBound
import all Peleg1989.Section2.Membership
import all Peleg1989.Section2.NPComplete
import all Peleg1989.Section2.Planar
import all Peleg1989.Section2.Reduction
import all Peleg1989.Section2.ReductionData
import all Peleg1989.Section2.Spanner
import all Peleg1989.Section2.UpperBound
import all Peleg1989.Section2.Verifier
import all Peleg1989.Section3.Algorithm
import all Peleg1989.Section3.Algorithm.CliqueTreeList
import all Peleg1989.Section3.Algorithm.Components
import all Peleg1989.Section3.Algorithm.Construction
import all Peleg1989.Section3.Algorithm.Leaders
import all Peleg1989.Section3.Algorithm.PolyTime
import all Peleg1989.Section3.Algorithm.RootedList
import all Peleg1989.Section3.Algorithm.TreeOfList
import all Peleg1989.Section3.CliqueTree
import all Peleg1989.Section3.Example
import all Peleg1989.Section3.FiveSpanner
import all Peleg1989.Section3.Separation
import all Peleg1989.Section3.SplitGraph
import all Peleg1989.Section3.StarSpanner
import all Peleg1989.Section4.EdgeConnectivity
import all Peleg1989.Section4.LowerBound
import all Peleg1989.Section4.NPComplete
import all Peleg1989.Section4.Reduction
import all Peleg1989.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/`. The
traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Lemma 2.3", ``External.Awerbuch1985.exists_partition),
   ("Lemma 2.7", ``External.Bollobas1978.exists_girth_ge),
   ("Edge Dominating Set", ``External.GareyJohnson1979.edgeDominatingSet_npComplete),
   ("Lemma 2.10", ``External.PelegUllman1987.exists_spanner_cube),
   ("split graphs", ``External.Golumbic1980.isChordal_of_isSplit),
   ("number of maximal cliques", ``External.Golumbic1980.card_maxClique_le),
   ("Theorem 3.4", ``External.Gilbert1984.exists_separating_clique),
   ("Theorem 3.8", ``External.Gavril1974.isChordal_iff_exists_isCliqueTree),
   ("Theorem 3.8, second part", ``External.Gavril1974.exists_mem_maxClique_iff)]

/-- The results of the paper, in the order of the paper, each with its label in
`docs/Peleg1989/paper_routes.tsv`. -/
meta def paperResults : List (String × Name) :=
  [("lem:2.1", ``Peleg1989.lemma2_1),
   ("ext:gt2", ``External.GareyJohnson1979.edgeDominatingSet_npComplete),
   ("thm:2.2", ``Peleg1989.theorem2_2),
   ("thm:2.2.two", ``Peleg1989.theorem2_2_two),
   ("fig:2", ``Peleg1989.figure2_ncard),
   ("fig:3", ``Peleg1989.figure3_isSpanner),
   ("lem:2.3", ``Peleg1989.lemma2_3),
   ("lem:2.3.alg", ``Peleg1989.lemma2_3_polyTime),
   ("thm:2.4", ``Peleg1989.theorem2_4),
   ("thm:2.4.alg", ``Peleg1989.theorem2_4_polyTime),
   ("cor:2.5", ``Peleg1989.corollary2_5),
   ("cor:2.5.alg", ``Peleg1989.corollary2_5_polyTime),
   ("cor:2.6", ``Peleg1989.corollary2_6),
   ("cor:2.6.alg", ``Peleg1989.corollary2_6_polyTime),
   ("lem:2.7", ``Peleg1989.lemma2_7),
   ("lem:2.8", ``Peleg1989.lemma2_8),
   ("thm:2.9", ``Peleg1989.theorem2_9),
   ("text:2-tight", ``Peleg1989.corollary2_6_lower_bound),
   ("text:2-tight.exponent", ``Peleg1989.corollary2_6_lower_bound_exponent),
   ("text:2-sparse", ``Peleg1989.hasOptimalSpanner_of_linear),
   ("text:2-degree", ``Peleg1989.boundedDegree_subset),
   ("text:2-networks", ``Peleg1989.networks_subset),
   ("text:2-planar", ``Peleg1989.planar_subset),
   ("text:2-diameter", ``Peleg1989.boundedDiameter),
   ("text:2-cube-girth", ``Peleg1989.egirth_cube),
   ("text:2-cube-spanner", ``Peleg1989.cube_two_spanner),
   ("text:2-cubes", ``Peleg1989.hasOptimalSpanner_cube),
   ("lem:2.10", ``Peleg1989.lemma2_10),
   ("text:3-split", ``Peleg1989.isChordal_of_isSplit),
   ("text:3-girth", ``Peleg1989.isTree_or_egirth_eq_three),
   ("text:3-induced", ``Peleg1989.IsChordal.induce),
   ("ext:max-cliques", ``External.Golumbic1980.card_maxClique_le),
   ("lem:3.1", ``Peleg1989.lemma3_1),
   ("thm:3.2", ``Peleg1989.theorem3_2),
   ("lem:3.3", ``Peleg1989.lemma3_3),
   ("fig:5", ``Peleg1989.figure5_isSpanner),
   ("thm:3.4", ``Peleg1989.theorem3_4),
   ("text:3-disjoint", ``Peleg1989.Separation.disjoint_edges),
   ("text:3-iterations", ``Peleg1989.Separation.le_logb_of_nonempty_level),
   ("lem:3.5", ``Peleg1989.Separation.lemma3_5),
   ("lem:3.6", ``Peleg1989.Separation.lemma3_6),
   ("thm:3.7", ``Peleg1989.theorem3_7),
   ("thm:3.8", ``Peleg1989.theorem3_8),
   ("ex:6", ``Peleg1989.figure6_spec),
   ("ex:6, other form", ``Peleg1989.figure7_spec),
   ("lem:3.9", ``Peleg1989.lemma3_9),
   ("text:3-share", ``Peleg1989.share_vertex_not_adj),
   ("lem:3.10", ``Peleg1989.RootedCliqueTree.lemma3_10),
   ("lem:3.11", ``Peleg1989.RootedCliqueTree.lemma3_11),
   ("lem:3.12", ``Peleg1989.RootedCliqueTree.lemma3_12),
   ("cor:3.13", ``Peleg1989.RootedCliqueTree.corollary3_13),
   ("text:3-shallowest", ``Peleg1989.RootedCliqueTree.existsUnique_isShallowest),
   ("lem:3.14", ``Peleg1989.RootedCliqueTree.lemma3_14),
   ("lem:3.15", ``Peleg1989.RootedCliqueTree.lemma3_15),
   ("text:3-e4", ``Peleg1989.RootedCliqueTree.edges_subset),
   ("text:3-overlap", ``Peleg1989.edges_overlap),
   ("text:3-overlap, other form", ``Peleg1989.RootedCliqueTree.edges₃_inter_edges₄_nonempty),
   ("lem:3.16", ``Peleg1989.RootedCliqueTree.lemma3_16),
   ("lem:3.17", ``Peleg1989.RootedCliqueTree.lemma3_17),
   ("thm:3.18", ``Peleg1989.theorem3_18),
   ("thm:3.18.alg", ``Peleg1989.theorem3_18_polyTime),
   ("text:4-np", ``Peleg1989.directed_npComplete),
   ("text:4-unique", ``Peleg1989.eq_of_uniquePaths),
   ("text:4-bipartite", ``Peleg1989.bipartiteDigraph_spec),
   ("lem:4.1", ``Peleg1989.lemma4_1),
   ("lem:4.1, other form", ``Peleg1989.lemma4_1_printed),
   ("thm:4.2", ``Peleg1989.theorem4_2),
   ("fig:10", ``Peleg1989.figure10)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Peleg1989/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Peleg1989Challenge.isSpanner_iff_of_connected,
   ``Peleg1989Challenge.lemma2_1,
   ``Peleg1989Challenge.mem_spannerProblem_iff,
   ``Peleg1989Challenge.mem_directedSpannerProblem_iff,
   ``Peleg1989Challenge.theorem2_2,
   ``Peleg1989Challenge.theorem2_2_two,
   ``Peleg1989Challenge.theorem2_4,
   ``Peleg1989Challenge.theorem2_4_polyTime,
   ``Peleg1989Challenge.corollary2_5,
   ``Peleg1989Challenge.corollary2_5_polyTime,
   ``Peleg1989Challenge.corollary2_6,
   ``Peleg1989Challenge.corollary2_6_polyTime,
   ``Peleg1989Challenge.theorem2_9,
   ``Peleg1989Challenge.lemma2_10,
   ``Peleg1989Challenge.theorem3_2,
   ``Peleg1989Challenge.lemma3_3,
   ``Peleg1989Challenge.theorem3_7,
   ``Peleg1989Challenge.theorem3_18,
   ``Peleg1989Challenge.theorem3_18_polyTime,
   ``Peleg1989Challenge.directed_npComplete,
   ``Peleg1989Challenge.lemma4_1,
   ``Peleg1989Challenge.lemma4_1_printed,
   ``Peleg1989Challenge.theorem4_2]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of this repository, the Solution included, but not the Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`Peleg1989).isPrefixOf m && m != `Peleg1989.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
