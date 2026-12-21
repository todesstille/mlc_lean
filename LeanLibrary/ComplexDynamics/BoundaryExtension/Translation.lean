module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Defs

public section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

theorem translate_jets (c : ℂ) {g : ℂ → ℂ} {l : ℂ} (ha : AnalyticAt ℂ g l) :
    deriv (fun u => c + g u) l = deriv g l ∧
    deriv (deriv (fun u => c + g u)) l = deriv (deriv g) l := by
  -- BEGIN PROOF
  have he : deriv (fun u ↦ c + g u) =ᶠ[𝓝 l] deriv g :=
    ha.eventually_analyticAt.mono (fun _ hu ↦ (hu.differentiableAt.hasDerivAt.const_add c).deriv)
  exact ⟨he.eq_of_nhds, he.deriv_eq⟩
  -- END PROOF

end LeanLibrary.BoundaryExtension
