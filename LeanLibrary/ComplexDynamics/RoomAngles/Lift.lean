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

theorem access_in_sector {g : ℂ → ℂ} {c x y w : ℂ} {a b : ℝ}
    (h : LandingPair c g x (direction a) (direction b))
    (ha : a < b) (hw : RayEnd c g w y) (hy : y ∈ raySector g x (direction a) (direction b)) :
    w ∈ direction '' Icc a b := by
  -- BEGIN PROOF
  have hl : Tendsto (dynRay g w) (𝓝[>] (0 : ℝ)) (𝓝 y) := hw.landing
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hR⟩ := (hp.and (hl.eventually ((sector_is_open h).mem_nhds hy))).exists
  obtain ⟨t, ht⟩ := lift_unit hw.unit
  obtain ⟨s, hs, he⟩ := lift_angle t a
  have he' := he.trans ht
  have hi := angle_inside h ha hs hr (he'.symm ▸ hR)
    (on_boundary_ray h.left hr) (on_boundary_ray h.right hr)
  exact ⟨s, ⟨hi.1.le, hi.2.le⟩, he'⟩
  -- END PROOF

end LeanLibrary.RoomAngles
