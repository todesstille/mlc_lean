module

public import LeanLibrary.ComplexDynamics.CircularDistance.Defs

public section

namespace LeanLibrary.CircularDistance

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
open LeanLibrary.ExternalEscape

theorem position_spec {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    position u v ∈ Ico 0 1 ∧ direction (position u v) = v/u := by
  -- BEGIN PROOF
  have hn : ‖v / u‖ = 1 := by rw [norm_div, hu, hv, div_one]
  obtain ⟨t, ht⟩ := lift_unit hn
  obtain ⟨q, hq, he⟩ := lift_angle t 0
  unfold position
  exact Classical.epsilon_spec (p := fun s : ℝ => s ∈ Ico 0 1 ∧ direction s = v / u) ⟨q, by simpa only [zero_add] using hq, he.trans ht⟩
  -- END PROOF

end LeanLibrary.CircularDistance
