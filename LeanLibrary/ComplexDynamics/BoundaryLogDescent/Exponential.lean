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

theorem descended_exp {S : Set Angle} {p f : Angle → ℂ} {L : ℂ → ℂ} {a b : ℂ}
    (he : ∀ u ∈ S, L (p u) = f u)
    (hf : ∀ u ∈ S, Complex.exp (f u) = pointRatio a b (p u)) :
    ∀ z ∈ p '' S, Complex.exp (L z) = pointRatio a b z := by
  -- BEGIN PROOF
  rintro _ ⟨u, hu, rfl⟩
  rw [he u hu, hf u hu]
  -- END PROOF

end LeanLibrary.BoundaryLogDescent
