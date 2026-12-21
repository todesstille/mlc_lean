module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem sum_support {P Q : Set ℂ} {a : ℂ} {H G : ℂ → ℂ}
    (hf : P.Finite) (hk : Q.Finite) (ha : a ∉ Q)
    (h : AnalyticOnNhd ℂ H Pᶜ) (g : AnalyticOnNhd ℂ G Qᶜ)
    (hl : Tendsto (fun w => (w-a)^2 * H w) (𝓝[≠] a) (𝓝 1)) (b : ℂ) :
    UnboundedSupport (fun w => H w + b * G w) := by
  -- BEGIN PROOF
  have han : AnalyticOnNhd ℂ (fun w => H w + b * G w) (P ∪ Q)ᶜ := by
    intro w hw
    exact (h w (fun hp => hw (Or.inl hp))).fun_add
      (analyticAt_const.fun_mul (g w (fun hq => hw (Or.inr hq))))
  have hga : ContinuousAt (fun w => b * G w) a :=
    continuousAt_const.mul (g a ha).continuousAt
  have hcont : ContinuousAt (fun w => (w - a) ^ 2 * (b * G w)) a :=
    ((continuousAt_id.sub continuousAt_const).pow 2).mul hga
  have hzero : (a - a) ^ 2 * (b * G a) = 0 := by simp
  have hlim : Tendsto (fun w => (w - a) ^ 2 * (b * G w)) (𝓝[≠] a) (𝓝 0) := by
    rw [← hzero]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply support_of_pole (hf.union hk) han (a := a)
  simpa only [mul_add, add_zero] using hl.add hlim
  -- END PROOF

end LeanLibrary.PairedContraction
