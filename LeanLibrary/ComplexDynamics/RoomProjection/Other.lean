module

public import LeanLibrary.ComplexDynamics.RoomProjection.Defs

public section

namespace LeanLibrary.RoomProjection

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

theorem other_side {g : ℂ → ℂ} {c x u v y : ℂ} {U W : Set ℂ} (hu : Room c U)
    (h : Cut c g x u v) (hx : x ∈ frontier U) (hi : U ⊆ raySector g x v u)
    (hy : Faces c g U W y) (hn : x ≠ y) : W ⊆ raySector g x v u := by
  -- BEGIN PROOF
  obtain ⟨hy', r, s, hk, hU, hW⟩ := hy
  have hx' := frontier_subset_closure hx
  have hy'' := frontier_subset_closure hy'
  have hf := (room_boundary_filled hu).1
  have hxs := side_from_closure (cut_reverse hk) hx' (hf hx') hn hU
  have hys := side_from_closure (cut_reverse h) hy'' (hf hy'') hn.symm hi
  exact hW.trans (subset_closure.trans (nested_sides (cut_reverse h) hk hn hxs hys))
  -- END PROOF

end LeanLibrary.RoomProjection
