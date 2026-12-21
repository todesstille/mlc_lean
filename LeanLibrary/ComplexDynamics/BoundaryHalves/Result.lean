module

public import LeanLibrary.ComplexDynamics.BoundaryHalves.Between
public import LeanLibrary.ComplexDynamics.BoundaryHalves.Beyond
public import LeanLibrary.ComplexDynamics.BoundaryHalves.Endpoints
public import LeanLibrary.ComplexDynamics.BoundaryHalves.Access
public import LeanLibrary.ComplexDynamics.BoundaryHalves.Conflict
public import LeanLibrary.ComplexDynamics.BoundaryHalves.Cases

public section
noncomputable section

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

variable {g : ℂ → ℂ} {c x y u v w : ℂ} {U : Set ℂ}

theorem cannot_straddle (h : RayModel c g) (hr : Room c U) (hz : (0:ℂ) ∈ U)
    (hx : x ∈ frontier U) (hy : y ∈ frontier U) (hn : x ≠ y) (hm : -x ≠ y)
    (hu : RayEnd c g u x) (hv : v ∈ allAccess g y) (hw : w ∈ allAccess g y)
    (hl : position u v < 1/2) (hh : 1/2 < position u w) : False := by
  obtain ⟨a,ha⟩ := lift_unit hu.unit
  have he : v ≠ w := fun e => (hl.trans hh).ne (congrArg (position u) e)
  have hc := point_cut h (hr.boundary hy) hv hw he
  have hp := (position_edges hu hc.pair.left hn hm).1
  have hq := (position_spec hu.unit hw.1).1.2
  have p := position_shift hu.unit hv.1 ha
  have q := position_shift hu.unit hw.1 ha
  have hk : LandingPair c g y (direction (a+position u v)) (direction (a+position u w)) := by
    rw [p,q]; exact hc.pair
  have ht : RayEnd c g (direction (a+1/2)) (-x) := by
    rw [half_turn,ha]; exact negative_end hu
  have hs : RayEnd c g (direction (a+1)) x := by
    have e : direction (a+1) = direction a := by simpa using direction_periodic a 1
    rw [e,ha]; exact hu
  have hi := tip_beyond (t := a+1) hk (by linarith) (by linarith) (by linarith) hs hn
  have hj := tip_between (t := a+1/2) hk (by linarith) (by linarith) (by linarith) ht hm
  rw [p,q] at hi hj
  exact boundary_conflict hr hz hx hy hn hm hc hi hj

theorem same_boundary_half (h : RayModel c g) (hr : Room c U) (hz : (0:ℂ) ∈ U)
    (hx : x ∈ frontier U) (hy : y ∈ frontier U) (hn : x ≠ y) (hm : -x ≠ y)
    (hu : RayEnd c g u x) (hv : v ∈ allAccess g y) (hw : w ∈ allAccess g y) :
    oneHalf (position u v) (position u w) := by
  have hv' : RayEnd c g v y := ⟨h.trace.chart,hv.1,hv.2⟩
  have hw' : RayEnd c g w y := ⟨h.trace.chart,hw.1,hw.2⟩
  exact half_alternatives (position_edges hu hv' hn hm).2 (position_edges hu hw' hn hm).2
    (cannot_straddle h hr hz hx hy hn hm hu hv hw)
    (cannot_straddle h hr hz hx hy hn hm hu hw hv)

end LeanLibrary.BoundaryHalves
