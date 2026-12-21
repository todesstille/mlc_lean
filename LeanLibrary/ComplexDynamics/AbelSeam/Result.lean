module

public import LeanLibrary.ComplexDynamics.AbelSeam.Parameter

/-! An analytic conjugacy on a fundamental strip with absolute constants. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.AbelSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.LogarithmicRotation

variable {z w : ℂ} {a b t B M : ℝ} {g f : ℂ → ℂ}

variable {G F W : ℂ → ℂ} {R : ℂ} {ε ρ : ℝ}

/-- Quantitative solution of the inverse Abel equation on one open fundamental strip. -/
structure Fundamental (F W : ℂ → ℂ) (R : ℂ) (ρ : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ W strip
  injective : InjOn W strip
  normalized : W midpoint = R + midpoint
  conjugates : ∀ z ∈ seam, W (z+1) = F (W z)
  displacement : ∀ z ∈ strip, W z ∈ closedBall (R+z) (ρ*weight z)
  tangent : ∀ z ∈ strip, ‖deriv W z - 1‖ ≤ ρ
  chord : ∀ z ∈ strip, ∀ w ∈ strip, ‖(W z - W w) - (z-w)‖ ≤ ρ*‖z-w‖

theorem fundamental_strip (s : Small G R ε ρ)
    (hf : ∀ w, F w = w+1+G w) : Fundamental F (inverseAbel G R) R ρ := by
  have hc := s.correction
  refine ⟨fun z hz => (analyticAt_const.add analyticAt_id).add (hc.analytic z hz),
    hc.inj R (by linarith [s.radius]),?_,fun _ hz => (s.equation hz).trans (hf _).symm,
    fun _ hz => hc.mem R hz,?_,fun _ hz _ hw => hc.chord R hz hw⟩
  · rw [inverseAbel,chart,s.normalized,add_zero]
  · intro z hz
    rw [inverseAbel,(hc.chart_deriv R hz).deriv,add_sub_cancel_left]
    exact hc.slope z hz

theorem Fundamental.lower (h : Fundamental F W R ρ) (hz : z ∈ strip) (hw : w ∈ strip) :
    (1-ρ)*‖z-w‖ ≤ ‖W z-W w‖ := by
  linarith [h.chord z hz w hw,norm_sub_norm_le (z-w) (W z-W w),norm_sub_rev (z-w) (W z-W w)]

theorem Fundamental.upper (h : Fundamental F W R ρ) (hz : z ∈ strip) (hw : w ∈ strip) :
    ‖W z-W w‖ ≤ (1+ρ)*‖z-w‖ := by
  linarith [h.chord z hz w hw,norm_sub_norm_le (W z-W w) (z-w)]

end LeanLibrary.AbelSeam
