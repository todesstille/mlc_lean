module

public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Entire
public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Prefix
public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Middle
public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Join
public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Open
public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Invariant
public import LeanLibrary.ComplexDynamics.PhaseNeighborhoods.Nested

public section
noncomputable section

namespace LeanLibrary.PhaseNeighborhoods

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalUniformization LeanLibrary.DynamicalRays
open LeanLibrary.ClosedRay LeanLibrary.RayKernel LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.SemicircleLift
open LeanLibrary.RayComplement
open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.GermTransfer
open LeanLibrary.SectorExterior
open LeanLibrary.RationalLanding LeanLibrary.FixedRayCycle LeanLibrary.ExternalEscape LeanLibrary.FixedPointAccess LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.ExternalInfinity LeanLibrary.ExteriorCollar LeanLibrary.BoundaryParametrization
open LeanLibrary.SectorProbe
open LeanLibrary.SectorBound
open LeanLibrary.TurnFactorization
open LeanLibrary.SectorDoubling
open LeanLibrary.OrientedSectors
open LeanLibrary.SmallSectorOpposite
open LeanLibrary.ExternalCoordinate
open LeanLibrary.SectorBiholomorphism
open LeanLibrary.RayOrder
open LeanLibrary.ExteriorSector
open LeanLibrary.SectorCoordinates
open LeanLibrary.SectorComponents
open LeanLibrary.SectorFrontier
open LeanLibrary.SectorPartition
open LeanLibrary.CyclicSectors
open LeanLibrary.UnitFractionOrbit LeanLibrary.SignedRayPortrait LeanLibrary.LiftedPortrait
open LeanLibrary.UnitFractionSectors
open LeanLibrary.SignedPrimaryLimb LeanLibrary.CanonicalFixedMarks LeanLibrary.CanonicalRays
open LeanLibrary.MarkedPrimaryLimb LeanLibrary.RayPersistence
open LeanLibrary.PrimarySectorTheorem
open LeanLibrary.SectorCuts
open LeanLibrary.CriticalCut
open LeanLibrary.QuadraticPreimage
open LeanLibrary.ConformalPullback
open LeanLibrary.QuadraticDegree
open LeanLibrary.ProperComponent
open LeanLibrary.DisjointSheets
open LeanLibrary.AngularWindows
open LeanLibrary.WindowPullback
open LeanLibrary.CentralWindows
open LeanLibrary.WindowSide
open LeanLibrary.CharacteristicGap
open LeanLibrary.OrbitCut
open LeanLibrary.CharacteristicBoundary
open LeanLibrary.ReturnPieces
open LeanLibrary.MilnorPullback
open LeanLibrary.ClosedBranch
open LeanLibrary.InnerDirections
open LeanLibrary.FourRayTips
open LeanLibrary.ReturnBoundary
open LeanLibrary.EdgeFibers
open LeanLibrary.FourRayReturn
open LeanLibrary.RayExceptions LeanLibrary.PeriodicDirections LeanLibrary.PeriodicLanding
open LeanLibrary.PeriodicSpacing
open LeanLibrary.PrimaryFourRays
open LeanLibrary.TrappedReturn
open LeanLibrary.ClosedReturnMap
open LeanLibrary.ClosedPullback
open LeanLibrary.ExternalPotential
open LeanLibrary.ConnectedSublevel
open LeanLibrary.SectorTruncation
open LeanLibrary.DecreasingContinua
open LeanLibrary.ReturnHeights
open LeanLibrary.ReturnIntersection
open LeanLibrary.FiniteBoundary
open LeanLibrary.FullTrappedSet
open LeanLibrary.FullCompactLog
open LeanLibrary.CriticalConnectivity
open LeanLibrary.ReturnConnectivity
open LeanLibrary.CompactUnivalence

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem phase_neighborhoods (h : ClosedReturn c g x a b m U y) :
    ∃ V, IsOpen V ∧ trapped c (m+1) U ⊆ V ∧
      ∀ i j : ℕ, i+j ≤ m → ConformalOn ((quadraticMap c)^[j])
        (phaseImage c V i) (phaseImage c V (i+j)) := by
  have hi : trapped c (m+1) U ⊆ closure U := trapped_inside
  obtain ⟨V,hv,hf⟩ := compact_univalence (trapped_compact c (m+1) U)
    (entire_iterate c m) (iterate_open c m) (h.branch.injective.mono hi)
    (fun z hz => h.branch.regular z (hi hz))
  refine ⟨V,hf.source,hv,?_⟩
  intro i j hij
  rw [← phase_join c V i j]
  exact conformal_of_injective (phase_open c hf.source i)
    (fun z _ => entire_iterate c j z) (iterate_open c j)
    (middle_inj (prefix_inj hf.bijective.injOn hij))

end LeanLibrary.PhaseNeighborhoods
