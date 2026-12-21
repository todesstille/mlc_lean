module

public import LeanLibrary.ComplexDynamics.AccessInterval.Defs

public section

namespace LeanLibrary.AccessInterval

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog
open LeanLibrary.BoundaryLogDescent
open LeanLibrary.DistinctLandingDensity LeanLibrary.SectorDoubling LeanLibrary.OrientedSectors
open LeanLibrary.SectorComponents LeanLibrary.MinimumArc LeanLibrary.SectorCuts LeanLibrary.RayOrder
open LeanLibrary.JuliaExpansion
open LeanLibrary.RoomSeparation
open LeanLibrary.SectorFrontier LeanLibrary.DisjointSheets
open LeanLibrary.CutNesting
open LeanLibrary.RoomProjection
open LeanLibrary.FiniteRoomTree
open LeanLibrary.SectorBiholomorphism LeanLibrary.CriticalCut LeanLibrary.SmallSectorOpposite
open LeanLibrary.SemicircleLift
open LeanLibrary.CriticalSide
open LeanLibrary.TransportProjection
open LeanLibrary.ProjectionOrbit
open LeanLibrary.DynamicRoot
open LeanLibrary.ExteriorSector LeanLibrary.SectorCoordinates LeanLibrary.OutsideGap
open LeanLibrary.RayAccumulation LeanLibrary.RayExceptions LeanLibrary.MonotoneExpansion LeanLibrary.OrderedReturn
open LeanLibrary.CircularDistance
open LeanLibrary.ShortAngularOrder
open LeanLibrary.FullPrimaryPortrait

theorem lifted_spread {g : ℂ → ℂ} {c x : ℂ} (h : ExteriorChart c g) (hx : x ≠ 0) (a : ℝ) :
    ∀ r ∈ accessLifts g x a, ∀ t ∈ accessLifts g x a, |r-t| < 1/2 := by
  -- BEGIN PROOF
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have hu' : RayEnd c g u x := ⟨h, hu.1, hu.2⟩
  have hv' : RayEnd c g v x := ⟨h, hv.1, hv.2⟩
  have hs := lifted_semicircle hv' hu' hx
  have he : liftedAccess g x a u - liftedAccess g x a v =
      (angularLift g x v - angularLift g x u) / (2 * Real.pi) := by
    unfold liftedAccess
    ring
  have hp : 0 < 2 * Real.pi := by positivity
  rw [he, abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  linarith
  -- END PROOF

end LeanLibrary.AccessInterval
