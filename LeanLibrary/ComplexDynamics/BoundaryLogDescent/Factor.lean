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

theorem choose_factor {S : Set Angle} {p f : Angle → ℂ}
    (he : ∀ u ∈ S, ∀ v ∈ S, p u = p v → f u = f v) :
    ∃ L : ℂ → ℂ, ∀ u ∈ S, L (p u) = f u := by
  -- BEGIN PROOF
  classical
  refine ⟨fun z => if hz : ∃ v ∈ S, p v = z then f hz.choose else 0, ?_⟩
  intro u hu
  have hp : ∃ v ∈ S, p v = p u := ⟨u, hu, rfl⟩
  simpa only [dite_eq_left hp] using he hp.choose hp.choose_spec.1 u hu hp.choose_spec.2
  -- END PROOF

end LeanLibrary.BoundaryLogDescent
