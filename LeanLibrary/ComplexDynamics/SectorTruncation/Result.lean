module

public import LeanLibrary.ComplexDynamics.SectorTruncation.Height
public import LeanLibrary.ComplexDynamics.SectorTruncation.Inner
public import LeanLibrary.ComplexDynamics.SectorTruncation.Boundary
public import LeanLibrary.ComplexDynamics.SectorTruncation.Interval
public import LeanLibrary.ComplexDynamics.SectorTruncation.Connected
public import LeanLibrary.ComplexDynamics.SectorTruncation.Decompose

public section
noncomputable section

namespace LeanLibrary.SectorTruncation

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

variable {g : ℂ → ℂ} {c x : ℂ} {a b : ℝ} {m : ℕ}

theorem sector_level (h : CharacteristicGap c g x a b m) :
    levelPart (closure (characteristicSector g x a b)) (potential c) 1 =
      (fun t => dynRay g (direction t) 1) '' Icc a b := by
  have he : ∀ t r : ℝ, 0 < r → potential c (dynRay g (direction t) r) = r :=
    fun t _ hr => ray_exact_height h.landing.left.chart t hr
  refine Subset.antisymm ?_ (level_image h he)
  rintro z ⟨hz,ht⟩
  rcases closed_alternative hz with hi | hf
  · exact sector_at_height h he hi ht
  · exact edge_at_height h he hf ht

theorem sector_cap (h : CharacteristicGap c g x a b m) :
    IsCompact (capSector c x g a b) ∧ IsConnected (capSector c x g a b) := by
  refine ⟨compact_low h.landing.left.chart isClosed_closure,
    connected_low (base_sector h).1.isPreconnected.closure (continuous_potential c) ?_⟩
  rw [sector_level h]
  exact arc_level_connected h.landing.left.chart h.lower

end LeanLibrary.SectorTruncation
