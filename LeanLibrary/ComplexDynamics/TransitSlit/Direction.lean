module

public import LeanLibrary.ComplexDynamics.TransitSlit.Slit

/-! TransitSlit — Direction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitSlit

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

open LeanLibrary.ParabolicCorrespondence

open LeanLibrary.LogarithmicRotation LeanLibrary.CylinderProjection
variable {ε δ : ℝ} {β : ℂ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity LeanLibrary.LiftIncrement
open LeanLibrary.AnalyticMotion
variable {α σ : ℕ → ℂ} {d : ℕ → ℕ} {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ}

theorem matched (ha : Tendsto α atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, α n ≠ 0)
    (hb : ∀ᶠ n in atTop, ‖(d n:ℂ) - (α n)⁻¹‖ ≤ B) :
    Tendsto (fun n => (d n:ℂ) * α n) atTop (𝓝 1) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hh := ha.norm.const_mul B
  rw [norm_zero,mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hn,hb] with n hi he
  rw [show (d n:ℂ)*α n - 1 = ((d n:ℂ)-(α n)⁻¹)*α n by
    rw [sub_mul,inv_mul_cancel₀ hi],norm_mul]
  exact mul_le_mul_of_nonneg_right he (norm_nonneg _)

theorem horizontal {c : ℝ} (hc : 0 < c) (he : 0 < ε)
    (ht : Tendsto (fun n => (d n:ℂ) * α n) atTop (𝓝 (c:ℂ))) :
    ∀ᶠ n in atTop, 0 < (α n).re ∧ |(α n).im| ≤ ε*(α n).re := by
  have hr : Tendsto (fun n => ((d n:ℂ)*α n).re) atTop (𝓝 c) := by
    simpa only [Function.comp_def,ofReal_re] using
      (Complex.continuous_re.tendsto (c:ℂ)).comp ht
  have hi : Tendsto (fun n => |((d n:ℂ)*α n).im|) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ofReal_im,abs_zero] using
      ((Complex.continuous_im.tendsto (c:ℂ)).comp ht).abs
  filter_upwards [hr.eventually (lt_mem_nhds hc),
    hi.eventually_lt (hr.const_mul ε) (mul_pos he hc)] with n hn hs
  rw [mul_re,natCast_re,natCast_im,zero_mul,sub_zero] at hn
  rw [mul_im,mul_re,natCast_re,natCast_im,zero_mul,add_zero,zero_mul,sub_zero,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hs
  refine ⟨pos_of_mul_pos_right hn (by positivity),?_⟩
  apply le_of_mul_le_mul_left _ (pos_of_mul_pos_left hn (pos_of_mul_pos_right hn (by positivity)).le)
  linarith

end LeanLibrary.TransitSlit
