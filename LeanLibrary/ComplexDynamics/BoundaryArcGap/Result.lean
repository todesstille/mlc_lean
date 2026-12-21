module

public import LeanLibrary.ComplexDynamics.BoundaryArcGap.Ends
public import LeanLibrary.ComplexDynamics.BoundaryArcGap.Limit
public import LeanLibrary.ComplexDynamics.BoundaryArcGap.Meeting
public import LeanLibrary.ComplexDynamics.BoundaryArcGap.Follow
public import LeanLibrary.ComplexDynamics.BoundaryArcGap.Connected

public section
noncomputable section

namespace LeanLibrary.BoundaryArcGap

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
open LeanLibrary.BoundaryHalves

variable {g : ℂ → ℂ} {c u x : ℂ} {U E : Set ℂ}

theorem attached_by_cut (h : RayModel c g) (hr : Room c U)
    (hx : x ∈ frontier U) (he : IsConnected E) (hi : E ⊆ filled c)
    (hd : ∀ z ∈ E, z ∉ closure U) (hm : x ∈ closure E) : ∃ v w, Cut c g x v w := by
  obtain ⟨b,hb⟩ := he.nonempty
  obtain ⟨y,hy,v,w,hc,hl,hh⟩ := gate_exists h hr (hi hb) (hd b hb)
  have hs := follow_external_set hr hy hc he.isPreconnected hi hd ⟨b,hb,hh⟩
  have heq := room_sector_meeting hr hx hc hl (closure_mono hs hm)
  exact ⟨v,w,heq.symm ▸ hc⟩

theorem gap_at_boundary (h : RayModel c g) (hr : Room c U)
    (hx : x ∈ frontier U) (hu : RayEnd c g u x) (ha : angularGapAt g U u) :
    ∃ v w, Cut c g x v w := by
  obtain ⟨S,hs,hi,hm,hd⟩ := ha
  obtain ⟨hf,ho⟩ := arc_outside h.trace hr hi hd
  exact attached_by_cut h hr hx (arc_connected h.trace hs hi) hf ho
    (arc_endpoint h.trace hu hi hm)

end LeanLibrary.BoundaryArcGap
