module

public import LeanLibrary.ComplexDynamics.InouShishikura.Preparation

public section

namespace LeanLibrary.InouShishikura

open Set Metric Filter
open scoped Topology

/-- Transfer analyticity from H via he and analyticAt_comp_iff_of_deriv_ne_zero. Then use the
chain rule at 0 and he.deriv_eq. No global inverse is needed. -/
theorem recover_outer {h G H : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 0) (hG1 : deriv G 0 = -2)
    (hH : AnalyticAt ℂ H 0) (hH1 : deriv H 0 = -2)
    (he : h ∘ G =ᶠ[𝓝 0] H) :
    AnalyticAt ℂ h 0 ∧ deriv h 0 = 1 := by
  -- BEGIN PROOF
  have hG_ne : deriv G 0 ≠ 0 := by
    rw [hG1]
    norm_num
  have hh : AnalyticAt ℂ h (G 0) :=
    (analyticAt_comp_iff_of_deriv_ne_zero hG hG_ne).mp (hH.congr he.symm)
  have hmul : deriv h (G 0) * deriv G 0 = 1 * deriv G 0 := by
    rw [← deriv_comp 0 hh.differentiableAt hG.differentiableAt, he.deriv_eq,
      hH1, one_mul, hG1]
  exact ⟨hG0 ▸ hh, hG0 ▸ mul_right_cancel₀ hG_ne hmul⟩
  -- END PROOF

end LeanLibrary.InouShishikura
