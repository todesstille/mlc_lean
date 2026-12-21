module

public import LeanLibrary.ComplexDynamics.PrimitiveParameter.Defs

public section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

theorem inverse_order {M b f : ℂ → ℂ} {a : ℂ}
    (hh : Coordinate M a b) (h0 : M a = 1)
    (ho : analyticOrderAt f a = 2) :
    analyticOrderAt (f ∘ b) 1 = 2 := by
  -- BEGIN PROOF
  have hb : b 1 = a := by simpa only [h0] using hh.left.self_of_nhds
  have hban : AnalyticAt ℂ b 1 := by simpa only [h0] using hh.inverse
  have hMan : AnalyticAt ℂ M (b 1) := hb.symm ▸ hh.analytic
  have hright : M ∘ b =ᶠ[𝓝 (1 : ℂ)] id := by
    change ∀ᶠ y in 𝓝 (1 : ℂ), M (b y) = y
    simpa only [h0] using hh.right
  have hone : deriv (M ∘ b) 1 = 1 := hright.deriv_eq.trans (deriv_id 1)
  have hne : deriv b 1 ≠ 0 := by
    intro hz
    rw [deriv_comp 1 hMan.differentiableAt hban.differentiableAt, hz, mul_zero] at hone
    exact zero_ne_one hone
  rw [analyticOrderAt_comp_of_deriv_ne_zero hban hne, hb, ho]
  -- END PROOF

end LeanLibrary.PrimitiveParameter
