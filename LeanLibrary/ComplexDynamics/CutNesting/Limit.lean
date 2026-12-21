module

public import LeanLibrary.ComplexDynamics.CutNesting.Defs

public section

namespace LeanLibrary.CutNesting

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

theorem side_from_closure {g : ℂ → ℂ} {c x u v y : ℂ} {U : Set ℂ} (h : Cut c g x u v)
    (hy : y ∈ closure U) (hf : y ∈ filled c) (hn : y ≠ x)
    (hi : U ⊆ raySector g x u v) : y ∈ raySector g x u v := by
  -- BEGIN PROOF
  exact closure_off_pair h.pair (closure_mono hi hy)
    (filled_off_pair h.pair.left h.pair.right hf hn)
  -- END PROOF

end LeanLibrary.CutNesting
