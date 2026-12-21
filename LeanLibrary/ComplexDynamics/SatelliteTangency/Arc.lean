module

public import LeanLibrary.ComplexDynamics.SatelliteTangency.Defs

public section

namespace LeanLibrary.SatelliteTangency

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem arc_derivative {l : ℂ} {F : ℂ → ℂ} (hf : AnalyticAt ℂ F l) :
    AnalyticAt ℂ (arc F l) 0 ∧ arc F l 0 = F l ∧
      deriv (arc F l) 0 = deriv F l * (l * Complex.I) := by
  -- BEGIN PROOF
  let g : ℂ → ℂ := fun t ↦ l * exp (t * I)
  have hg₀ : g 0 = l := by simp [g]
  have hg : AnalyticAt ℂ g 0 :=
    analyticAt_const.fun_mul (analyticAt_id.fun_mul analyticAt_const).cexp'
  have hder : HasDerivAt g (l * I) 0 := by
    simpa only [one_mul, zero_mul, exp_zero] using
      (((hasDerivAt_id' (0 : ℂ)).mul_const I).cexp.const_mul l)
  exact ⟨hf.comp_of_eq hg hg₀, congrArg F hg₀,
    (hf.differentiableAt.hasDerivAt.comp_of_eq 0 hder hg₀.symm).deriv⟩
  -- END PROOF

end LeanLibrary.SatelliteTangency
