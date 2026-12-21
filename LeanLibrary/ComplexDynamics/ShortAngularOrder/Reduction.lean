module

public import LeanLibrary.ComplexDynamics.ShortAngularOrder.Defs

public section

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

theorem position_reduction {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    position (u^2) (v^2) =
      if position u v < 1/2 then 2*position u v else 2*position u v - 1 := by
  -- BEGIN PROOF
  have hu' : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hv' : ‖v ^ 2‖ = 1 := by rw [norm_pow, hv, one_pow]
  obtain ⟨⟨h0, h1⟩, hratio⟩ := position_spec hu hv
  have he : direction (2 * position u v) = v ^ 2 / u ^ 2 := by
    rw [lift_square, hratio, div_pow]
  split_ifs with hs
  · exact position_of_ratio hu' hv' ⟨by linarith, by linarith⟩ he
  · have hwrap : direction (2 * position u v - 1) = direction (2 * position u v) := by
      simpa only [Int.cast_neg, Int.cast_one, sub_eq_add_neg] using
        direction_periodic (2 * position u v) (-1)
    exact position_of_ratio hu' hv' ⟨by linarith [le_of_not_gt hs], by linarith⟩ (hwrap.trans he)
  -- END PROOF

end LeanLibrary.ShortAngularOrder
