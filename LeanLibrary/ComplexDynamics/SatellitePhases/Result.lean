module

public import LeanLibrary.ComplexDynamics.SatellitePhases.Choose
public import LeanLibrary.ComplexDynamics.SatellitePhases.Start
public import LeanLibrary.ComplexDynamics.SatellitePhases.Transfer
public import LeanLibrary.ComplexDynamics.SatellitePhases.Tip
public import LeanLibrary.ComplexDynamics.SatellitePhases.Bounded
public import LeanLibrary.ComplexDynamics.SatellitePhases.Intersection

public section
noncomputable section

namespace LeanLibrary.SatellitePhases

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
open LeanLibrary.PhaseNeighborhoods

variable {p i j : ℕ} {rev : Bool} {H U : Set ℂ} {c y : ℂ}

theorem primary_phases_closed (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) (k : PrimaryReturn p rev c U y) :
    ∀ i < p, phaseImage c (trapped c p U) i ⊆ closure (primarySector p rev c i) :=
  phase_forward_closure (phase_base hp k) (primary_sectors hp h hc).2.2.1

theorem phase_contact (hp : 1 < p) (h : ClosedLimb p rev H)
    (hc : c ∈ primarySide p rev H) (k : PrimaryReturn p rev c U y)
    (hi : i < p) (hj : j < p) (hne : i ≠ j) :
    phaseImage c (trapped c p U) i ∩ phaseImage c (trapped c p U) j = {alphaPoint c} := by
  have he := primary_phases_closed hp h hc k
  have ht := phase_tip k (primary_cycle hp h hc).fixed
  rw [show p-1+1 = p by omega] at ht
  exact phase_intersection (primary_cycle hp h hc).toSectorFan hi hj hne
    (he i hi) (he j hj) (phase_filled _ _ _ _) (ht i) (ht j)

end LeanLibrary.SatellitePhases
