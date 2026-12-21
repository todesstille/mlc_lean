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

theorem outside_source {g : ℂ → ℂ} {c x u v y : ℂ} {U : Set ℂ} (hu : Room c U)
    (h : Cut c g x u v) (hx : x ∈ frontier U) (hi : U ⊆ raySector g x v u)
    (hy : Gate c g U 0 y) (hn : x ≠ y) :
    (0:ℂ) ∉ raySector g x u v ∧ ∃ a ∈ U, -a ∈ raySector g x v u := by
  -- BEGIN PROOF
  obtain ⟨r, s, d, hk, hd, hnarrow, hU, h0⟩ := critical_projection hy
  have hfaces : Faces c g U (raySector g y s r) y :=
    ⟨hy.1, s, r, cut_reverse hk, hU, Subset.rfl⟩
  have hside := other_side hu h hx hi hfaces hn
  refine ⟨fun hz => Set.disjoint_left.mp (sector_disjoint g x u v) hz (hside h0), ?_⟩
  obtain ⟨a, ha⟩ := hu.connected.nonempty
  exact ⟨a, ha, hside (closed_antipode hk hd hnarrow a (subset_closure (hU ha)))⟩
  -- END PROOF

end LeanLibrary.TransportProjection
