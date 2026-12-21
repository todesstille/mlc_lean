module

public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Avoid
public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Coordinates
public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Push
public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Grid
public import LeanLibrary.ComplexDynamics.FiniteAngularArc.Positive

public section
noncomputable section

namespace LeanLibrary.FiniteAngularArc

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
open LeanLibrary.BoundaryArcGap

theorem gap_of_fixed {g : ℂ → ℂ} {U : Set ℂ} {n : ℕ} {u v : ℂ}
    (hr : OrderReturn (roomAngles g U) u n) (hn : 0 < n) (hu : periodicDirection n u)
    (hm : MapsTo (squareIter n) (roomAngles g U) (roomAngles g U))
    (hv : v ∈ roomAngles g U) (he : squareIter n v = v) (hd : u ≠ v)
    (hh : position u v ≠ 1/2) : angularGapAt g U u := by
  have hs : ∀ z ∈ roomAngles g U, ‖z‖ = 1 := fun _ hz => room_angle_unit hz
  have hf := finite_interval hn hs (fixed_interval hr hn hu hs hm hv he)
  obtain ⟨a,b,r,ha,hb,hr',he',ht⟩ :=
    half_coordinates hu.1 (hs _ hv) (position_positive hu.1 (hs _ hv) hd) hh
  obtain ⟨S,hc,hi,hl,hf'⟩ := short_interval hf ha hb r hr'
  exact arc_from_interval hc hi hl hf' he' ht (Subset.refl _)

end LeanLibrary.FiniteAngularArc
