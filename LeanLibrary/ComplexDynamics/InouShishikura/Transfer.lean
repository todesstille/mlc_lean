module

public import LeanLibrary.ComplexDynamics.InouShishikura.Preparation

public section

namespace LeanLibrary.InouShishikura

open Set Metric Filter
open scoped Topology

/-- Use iteratedDeriv_comp_two and congruence of derivatives of germs. Derive 4 * (deriv (deriv
h) 0 - 5) = -iteratedDeriv 2 G 0 and take norms. Convert via iteratedDeriv_succ. -/
theorem transfer_second {h G H : ℂ → ℂ}
    (hh : AnalyticAt ℂ h 0) (hh1 : deriv h 0 = 1)
    (hG : AnalyticAt ℂ G 0) (hG0 : G 0 = 0) (hG1 : deriv G 0 = -2)
    (hG2 : ‖iteratedDeriv 2 G 0‖ ≤ 8)
    (hH2 : iteratedDeriv 2 H 0 = 20) (he : h ∘ G =ᶠ[𝓝 0] H) :
    ‖deriv (deriv h) 0 - 5‖ ≤ 2 := by
  -- BEGIN PROOF
  have hhG : ContDiffAt ℂ 2 h (G 0) := by
    rw [hG0]
    exact hh.contDiffAt
  have hchain := iteratedDeriv_comp_two hhG (hG.contDiffAt : ContDiffAt ℂ 2 G 0)
  rw [(he.iteratedDeriv_eq 2).trans hH2, hG0, hG1, hh1, one_mul] at hchain
  have hdiff : 4 * (iteratedDeriv 2 h 0 - 5) = -iteratedDeriv 2 G 0 := by
    calc
      4 * (iteratedDeriv 2 h 0 - 5) = iteratedDeriv 2 h 0 * (-2) ^ 2 - 20 := by ring
      _ = -iteratedDeriv 2 G 0 := by rw [hchain]; ring
  have hnorm := congrArg (fun z : ℂ ↦ ‖z‖) hdiff
  rw [norm_mul, Complex.norm_ofNat, norm_neg, iteratedDeriv_succ, iteratedDeriv_one] at hnorm
  linarith
  -- END PROOF

end LeanLibrary.InouShishikura
