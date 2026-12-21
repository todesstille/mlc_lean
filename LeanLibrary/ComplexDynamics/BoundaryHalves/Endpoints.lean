module

public import LeanLibrary.ComplexDynamics.BoundaryHalves.Defs

public section

namespace LeanLibrary.BoundaryHalves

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
open LeanLibrary.AccessInterval
open LeanLibrary.RoomAngles
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections
open LeanLibrary.RoomReturnOrder
open LeanLibrary.InvariantHalf
open LeanLibrary.TrappedReturn
open LeanLibrary.CriticalSymmetry

theorem position_edges {g : ℂ → ℂ} {c x y u v : ℂ}
    (hu : RayEnd c g u x) (hv : RayEnd c g v y) (hn : x ≠ y) (hm : -x ≠ y) :
    0 < position u v ∧ position u v ≠ 1/2 := by
  -- BEGIN PROOF
  obtain ⟨a, ha⟩ := lift_unit hu.unit
  have he := position_shift hu.unit hv.unit ha
  refine ⟨lt_of_le_of_ne (position_spec hu.unit hv.unit).1.1 ?_, ?_⟩
  · intro h0
    rw [← h0, add_zero, ha] at he
    exact hn (landing_unique (he ▸ hu.landing) hv.landing)
  · intro hhalf
    rw [hhalf, half_turn, ha] at he
    exact hm (landing_unique (he ▸ (negative_end hu).landing) hv.landing)
  -- END PROOF

end LeanLibrary.BoundaryHalves
