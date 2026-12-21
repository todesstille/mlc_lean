module

public import LeanLibrary.ComplexDynamics.RayRatioAgreement.Defs

public section

namespace LeanLibrary.RayRatioAgreement

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.LogSeparation LeanLibrary.SlitRatio LeanLibrary.ConstantPortrait
open LeanLibrary.ExteriorRatioLog
open LeanLibrary.ClosedParameters LeanLibrary.ParameterRays LeanLibrary.ParameterHeight
open LeanLibrary.LocalSlit LeanLibrary.SlitConnectivity LeanLibrary.GreenContinuity LeanLibrary.VanishingArgument

theorem equal_near_infinity {f g : ℝ → ℂ} {T : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0))
    (he : ∀ t ∈ Ici T, Complex.exp (f t) = Complex.exp (g t)) :
    ∃ t ∈ Ici T, f t = g t := by
  -- BEGIN PROOF
  have hi : Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) :=
    isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
  have hlim : Tendsto Complex.im (𝓝 0) (𝓝 (0 : ℝ)) := by
    simpa only [Complex.zero_im] using Complex.continuous_im.continuousAt (x := (0 : ℂ)).tendsto
  have hfg : ∀ᶠ t : ℝ in atTop, t ∈ Ici T ∧ f t = g t := by
    filter_upwards [eventually_ge_atTop T, (hlim.comp hf).eventually hi,
      (hlim.comp hg).eventually hi] with t ht htF htG
    refine ⟨ht, ?_⟩
    change (f t).im ∈ Ioo (-Real.pi) Real.pi at htF
    change (g t).im ∈ Ioo (-Real.pi) Real.pi at htG
    rw [← Complex.log_exp htF.1 htF.2.le, he t ht, Complex.log_exp htG.1 htG.2.le]
  exact hfg.exists
  -- END PROOF

end LeanLibrary.RayRatioAgreement
