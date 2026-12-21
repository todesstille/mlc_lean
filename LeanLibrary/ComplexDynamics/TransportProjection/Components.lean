module

public import LeanLibrary.ComplexDynamics.TransportProjection.Defs

public section

namespace LeanLibrary.TransportProjection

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

theorem opposite_rooms {g : ℂ → ℂ} {c x u v a b : ℂ} {U V : Set ℂ}
    (hu : Room c U) (hv : Room c V) (hx : x ∈ frontier U) (h : Cut c g x u v)
    (ha : a ∈ U) (hb : b ∈ V) (hi : a ∈ raySector g x v u) (hj : b ∈ raySector g x u v) :
    Faces c g U V x := by
  -- BEGIN PROOF
  have hbdy := hu.boundary hx
  have hxU : x ∉ U := fun hz => (room_boundary_filled hu).2 x hz hbdy
  have hxV : x ∉ V := fun hz => (room_boundary_filled hv).2 x hz hbdy
  have hswap : Cut c g x v u :=
    ⟨⟨h.pair.parameter, h.pair.orbit, h.pair.nonzero, h.pair.right, h.pair.left⟩,
      h.distinct.symm⟩
  obtain ⟨d, hd⟩ := cut_width h
  obtain ⟨e, he⟩ := cut_width hswap
  exact ⟨hx, u, v, h,
    stay_in_side hswap he hu.connected.isPreconnected hu.inside hxU ha hi,
    stay_in_side h hd hv.connected.isPreconnected hv.inside hxV hb hj⟩
  -- END PROOF

end LeanLibrary.TransportProjection
