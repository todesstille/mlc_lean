module

public import LeanLibrary.ComplexDynamics.ReturnConnectivity.Lift
public import LeanLibrary.ComplexDynamics.ReturnConnectivity.Necessary
public import LeanLibrary.ComplexDynamics.ReturnConnectivity.Critical
public import LeanLibrary.ComplexDynamics.ReturnConnectivity.Return
public import LeanLibrary.ComplexDynamics.ReturnConnectivity.Separate

public section
noncomputable section

namespace LeanLibrary.ReturnConnectivity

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

variable {g : ℂ → ℂ} {c x y : ℂ} {a b : ℝ} {m : ℕ} {U : Set ℂ}

theorem connected_iff_critical (h : ClosedReturn c g x a b m U y) :
    IsConnected (trapped c (m+1) U) ↔ c ∈ trapped c (m+1) U :=
  ⟨fun hs => lift_contains_critical (trapped_compact _ _ _) (trapped_full h) hs (lift_trapped h),
    trapped_connected h⟩

theorem return_connectivity (h : ClosedReturn c g x a b m U y) :
    IsCompact (trapped c (m+1) U) ∧ IsConnected (trapped c (m+1) U)ᶜ ∧
    frontier U ∩ trapped c (m+1) U = {x,y} ∧
    ((quadraticMap c)^[m+1]) '' trapped c (m+1) U = trapped c (m+1) U ∧
    (IsConnected (trapped c (m+1) U) ↔
      ∀ n : ℕ, ((quadraticMap c)^[m+1])^[n] c ∈ closure U) :=
  ⟨trapped_compact _ _ _,trapped_full h,trapped_boundary h.gap h.result,trapped_onto h,
    (connected_iff_critical h).trans (return_criterion h.gap.landing.parameter)⟩

end LeanLibrary.ReturnConnectivity
