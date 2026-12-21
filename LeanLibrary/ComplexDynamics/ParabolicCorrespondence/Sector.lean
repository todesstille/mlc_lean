module

public import LeanLibrary.ComplexDynamics.RayDescent.Result

/-! Uniform parabolic orbit correspondence after Kapiamba (v1), §6. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicCorrespondence

open Complex Function Set Filter Metric Topology
open LeanLibrary.MovingPhase LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.MeridianArc LeanLibrary.RayDescent LeanLibrary.ParameterRays
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions
variable {ρ B r h : ℝ} {a s v w z u : ℂ} {n m q : ℕ} {F G : ℂ → ℂ}

/-- The positive sector in the local rotation coordinate. The negative
sector will use the reflected input to this chart. -/
def wedge (ρ : ℝ) : Set ℂ := {a | ‖a‖ < ρ ∧ |a.im| < a.re}

theorem nonzero (ha : a ∈ wedge ρ) : a ≠ 0 := by
  intro h
  have hh := ha.2
  simp [h] at hh

theorem sector_disk (hρ : 0 < ρ) (hn : 2*r+ρ⁻¹ < (n:ℝ)) (hz : ‖z‖ ≤ r) :
    (n:ℂ)-z ≠ 0 ∧ angle n z ∈ wedge ρ := by
  have hp := inv_pos.mpr hρ
  have hr := norm_nonneg z
  have hl : ρ⁻¹ < ‖(n:ℂ)-z‖ := by
    have hh := norm_sub_norm_le (n:ℂ) z
    rw [norm_natCast] at hh
    linarith
  have hh := norm_pos_iff.mp (hp.trans hl)
  refine ⟨hh,?_,?_⟩
  · rw [angle,norm_inv]
    exact (inv_lt_comm₀ (hp.trans hl) hρ).mpr hl
  rw [angle,inv_im,inv_re,abs_div,abs_neg,abs_of_pos (normSq_pos.mpr hh)]
  apply (div_lt_div_iff_of_pos_right (normSq_pos.mpr hh)).mpr
  rw [sub_re,sub_im,natCast_re,natCast_im,zero_sub,abs_neg]
  linarith [abs_im_le_norm z,(abs_le.mp (abs_re_le_norm z)).2]

theorem contraction (hρ : 0 < ρ) (hB : 0 < B) (hn : 8*B+ρ⁻¹ < (n:ℝ))
    (hf : AnalyticOnNhd ℂ F (wedge ρ)) (hb : ∀ a ∈ wedge ρ, ‖F a‖ ≤ B) :
    Small (F ∘ angle n) 0 (2*B) := by
  have he (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (2 * (2 * B))) :=
    sector_disk hρ (by linarith : 2*(2*(2*B))+ρ⁻¹ < (n:ℝ)) (mem_closedBall_zero_iff.mp hz)
  refine ⟨by positivity, hf.comp ?_ (fun z hz => (he z hz).2),?_⟩
  · intro z hz
    exact (analyticAt_const.sub analyticAt_id).inv (he z hz).1
  intro z hz
  rw [dist_zero_right,Function.comp_apply]
  linarith [hb _ (he z hz).2]

end LeanLibrary.ParabolicCorrespondence
