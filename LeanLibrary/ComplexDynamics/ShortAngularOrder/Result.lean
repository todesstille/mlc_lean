module

public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Order
public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Doubled
public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Reduction
public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Short
public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Half
public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Shift
public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Zero

public section
noncomputable section

namespace LeanLibrary.ShortAngularOrder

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

variable {S : Set ℂ} {u v w : ℂ}

theorem order_on_short (h : ShortSet S) (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (hl : position u v < position u w) : position (u^2) (v^2) < position (u^2) (w^2) := by
  obtain ⟨T,hi,hd⟩ := h
  obtain ⟨a,ha,rfl⟩ := hi hu
  obtain ⟨b,hb,rfl⟩ := hi hv
  obtain ⟨d,hd',rfl⟩ := hi hw
  have ab := hd a ha b hb
  have ad := hd a ha d hd'
  rw [direct_position ab,direct_position ad] at hl
  rw [position_doubled ab,position_doubled ad]
  exact linear_arc_order ab ad (hd b hb d hd') hl

theorem order_on_half (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hh : oneHalf (position u v) (position u w)) (hl : position u v < position u w) :
    position (u^2) (v^2) < position (u^2) (w^2) := by
  rw [position_reduction hu hv,position_reduction hu hw]
  exact preserve_half hh hl

end LeanLibrary.ShortAngularOrder
