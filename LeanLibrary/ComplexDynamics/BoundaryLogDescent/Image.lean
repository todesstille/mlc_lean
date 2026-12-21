module

public import LeanLibrary.ComplexDynamics.BoundaryLogDescent.Defs

public section

namespace LeanLibrary.BoundaryLogDescent

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExternalApproximants LeanLibrary.ExternalSeries LeanLibrary.ExternalUniformization
open LeanLibrary.ExteriorLogarithm LeanLibrary.DynamicalRays LeanLibrary.RationalLanding
open LeanLibrary.ClosedRay LeanLibrary.KernelEdges LeanLibrary.RayReciprocity LeanLibrary.RayComplement
open LeanLibrary.SeparatedLanding LeanLibrary.BoundaryParametrization LeanLibrary.SectorExterior
open LeanLibrary.JointRayTrace
open LeanLibrary.SquareLogarithm LeanLibrary.LogSeparation
open LeanLibrary.AngularLog

theorem boundary_image_angles {g : ℂ → ℂ} {c : ℂ} {U : Set ℂ} (h : ContinuousLanding c g)
    (hi : frontier U ⊆ juliaBoundary c) :
    (fun u : Angle => traceRay g u) '' boundaryAngles g U = frontier U := by
  -- BEGIN PROOF
  apply Subset.antisymm
  · rintro x ⟨u, hu, rfl⟩
    exact hu
  · intro x hx
    have hm := hi hx
    rw [← h.image] at hm
    obtain ⟨u, hu, he⟩ := hm
    have hs : traceRay g u ∈ frontier U := he.symm ▸ hx
    exact ⟨⟨u, hu⟩, hs, he⟩
  -- END PROOF

end LeanLibrary.BoundaryLogDescent
