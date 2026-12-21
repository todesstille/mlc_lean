module

public import LeanLibrary.ComplexDynamics.ParabolicDrift.Factor
public import LeanLibrary.ComplexDynamics.ParabolicDrift.Step
public import LeanLibrary.ComplexDynamics.ParabolicDrift.Continuous
public import LeanLibrary.ComplexDynamics.ParabolicDrift.Limit
public import LeanLibrary.ComplexDynamics.ParabolicDrift.Punctured
public import LeanLibrary.ComplexDynamics.ParabolicDrift.Positive

public section
noncomputable section

namespace LeanLibrary.ParabolicDrift

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants
open LeanLibrary.JuliaExpansion LeanLibrary.ParabolicRoots
open LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.HyperbolicLanding LeanLibrary.PostcriticalDisk
open LeanLibrary.ParabolicPostclosure

variable {f : ℂ → ℂ} {a : ℂ} {ν : ℕ}

theorem parabolic_drift (h : Dynamics.HasParabolicPetalNumber f a ν) :
    ∃ A : ℂ, A ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball a r, z ≠ a →
      f z ≠ a ∧ (petalScale a A ν z).re + 1/2 ≤ (petalScale a A ν (f z)).re := by
  obtain ⟨hn,g,hg,ha,he⟩ :=
    Dynamics.hasParabolicPetalNumber_iff_exists_eventuallyEq_pow_mul.mp h
  obtain ⟨hc,hv⟩ := factor_continuous hn hg.continuousAt
  have ht := step_limit hn hg.continuousAt ha hc hv
  have hl : Tendsto (petalFactor a ν g) (𝓝 a) (𝓝 1) := by
    simpa only [hv] using hc.tendsto
  refine ⟨g a,ha,positive_drift ht ?_⟩
  exact scale_difference hn ha he rfl hl (fun _ _ _ => return_factor)
    (fun _ _ _ _ => scale_step hn ha)

end LeanLibrary.ParabolicDrift
