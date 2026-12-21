module

public import LeanLibrary.ComplexDynamics.RoomSeparation.Defs

public section

namespace LeanLibrary.RoomSeparation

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

theorem regular_boundary {g : ℂ → ℂ} {c x : ℂ} (h : RayModel c g) (hx : x ∈ juliaBoundary c) :
    AvoidsZero c x ∧ x ≠ 0 := by
  -- BEGIN PROOF
  have hn : ∀ y ∈ juliaBoundary c, y ≠ 0 := by
    intro y hy he
    exact h.regular (he ▸ hy)
  exact ⟨fun n => hn _ (boundary_iterate (boundary_julia c) n hx), hn x hx⟩
  -- END PROOF

end LeanLibrary.RoomSeparation
