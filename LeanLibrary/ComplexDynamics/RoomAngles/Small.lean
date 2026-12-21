module

public import LeanLibrary.ComplexDynamics.RoomAngles.Defs

public section

namespace LeanLibrary.RoomAngles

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

theorem room_coverage {g : ℂ → ℂ} {c x : ℂ} {U : Set ℂ} {a b : ℝ}
    (hr : Room c U) (h : Cut c g x (direction a) (direction b))
    (hi : U ⊆ raySector g x (direction a) (direction b))
    (hp : ∀ y w, RayEnd c g w y → y ∈ raySector g x (direction a) (direction b) →
      w ∈ direction '' Icc a b) :
    roomAngles g U ⊆ allAccess g x ∪ direction '' Icc a b := by
  -- BEGIN PROOF
  rintro w ⟨y, hy, hw⟩
  by_cases he : y = x
  · subst y
    exact Or.inl hw
  · have hyc := frontier_subset_closure hy
    have hes : RayEnd c g w y := ⟨h.pair.left.chart, hw.1, hw.2⟩
    exact Or.inr (hp y w hes (side_from_closure h hyc ((room_boundary_filled hr).1 hyc) he hi))
  -- END PROOF

end LeanLibrary.RoomAngles
