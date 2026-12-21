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

theorem inside_source {g : ℂ → ℂ} {c x u v : ℂ} {U : Set ℂ}
    (h : Cut c g x u v) (hi : U ⊆ raySector g x v u) (hz : (0:ℂ) ∈ U) :
    (0:ℂ) ∉ raySector g x u v ∧ ∃ a ∈ U, -a ∈ raySector g x v u := by
  -- BEGIN PROOF
  have hzero := hi hz
  refine ⟨fun hz' => Set.disjoint_left.mp (sector_disjoint g x u v) hz' hzero, 0, hz, ?_⟩
  simpa only [neg_zero] using hzero
  -- END PROOF

end LeanLibrary.TransportProjection
