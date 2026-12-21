module

public import LeanLibrary.ComplexDynamics.RoomReturnOrder.Iterate
public import LeanLibrary.ComplexDynamics.RoomReturnOrder.First
public import LeanLibrary.ComplexDynamics.RoomReturnOrder.Later
public import LeanLibrary.ComplexDynamics.RoomReturnOrder.Orbit
public import LeanLibrary.ComplexDynamics.RoomReturnOrder.Access

public section
noncomputable section

namespace LeanLibrary.RoomReturnOrder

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

variable {ι : Type} {c u : ℂ} {g : ℂ → ℂ} {U : ι → Set ℂ} {σ : ι → ι} {o : ι} {n : ℕ}

theorem order_return (h : RoomCycle c U σ o n) (hm : RayModel c g)
    (hu : u ∈ roomAngles g (U o)) (he : squareIter n u = u) :
    MapsTo (squareIter n) (roomAngles g (U o)) (roomAngles g (U o)) ∧
    OrderReturn (roomAngles g (U o)) u n := by
  let S := fun i => roomAngles g (U i)
  have hf : ∀ i, MapsTo (fun z : ℂ => z^2) (S i) (S (σ i)) :=
    fun i => room_angle_step hm (h.room i) (h.room _) (h.forward i)
  have hi := iterate_room_angles o hf
  constructor
  · have hs := hi n
    rw [h.period] at hs
    exact hs
  intro v hv w hw hh hl
  have hn := later_steps (u := u) (v := v) (w := w) (S := fun k => S (σ^[k] o)) (orbit_short h hm)
    (fun k => hi k hu) (fun k => hi k hv) (fun k => hi k hw)
    (order_first hu hv hw hh hl) (show 0 < n by have := h.length; omega)
  rwa [he] at hn

end LeanLibrary.RoomReturnOrder
