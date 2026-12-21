module

public import LeanLibrary.ComplexDynamics.FlightTransport.Calibrate

/-! FlightTransport — Mass. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightTransport

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

theorem linear (hu : Tendsto u atTop (𝓝 t)) (hv : Tendsto v atTop (𝓝 w))
    (hw : incoming w s) :
    Tendsto (fun j => endPoint u v j - mass j * driver j.2 (sample u j.2)) nested (𝓝 s) := by
  let R := 8*(‖s‖+‖slope₀*(t-base)‖+1)
  have he := early_limit hu hv hw
  have h₁ : ∀ᶠ j in nested, ‖driver j.2 (sample u j.2)‖ < R/8 :=
    ((driven hu).comp second_time).norm.eventually (gt_mem_nhds
      (by unfold R;linarith [norm_nonneg s]))
  have h₂ : ∀ᶠ j in nested, ‖change j.2 (sample u j.2) (v j.2) j.1‖ < R/8 :=
    he.norm.eventually (gt_mem_nhds (by unfold R;linarith [norm_nonneg (slope₀*(t-base))]))
  have h₃ : ∀ᶠ j in nested, j.1 ≤ j.2+1-j.1 := by
    refine eventually_curry_iff.mpr (Eventually.of_forall fun m => ?_)
    filter_upwards [eventually_ge_atTop (2*m)] with n hn
    omega
  have hR : 1 ≤ R := by unfold R;linarith [norm_nonneg s,norm_nonneg (slope₀*(t-base))]
  refine (Metric.tendsto_nhds.mpr ?_)
  intro ε hε
  filter_upwards [h₁,h₂,h₃,second_time.eventually (eventually_gt_atTop 0),
    early_zero.eventually (lt_mem_nhds (by norm_num : -(1:ℝ)/4 < 0)),
    (small_error (16*R)).eventually (gt_mem_nhds zero_lt_one),
    (small_error (4*R^2)).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp he _ (half_pos hε)] with j h₁' h₂' h₃' hn hx hd h₄ h₅
  have hh := (controlled hn h₃' (Nat.sub_le _ _) hx.le hR hd.le h₁'.le h₂'.le).2
  refine (dist_triangle _ _ _).trans_lt (add_lt_add ?_ h₅ |>.trans_eq (add_halves ε))
  rw [dist_eq_norm,sub_right_comm]
  exact hh.trans_lt h₄

theorem mass_limit : Tendsto mass nested (𝓝 slope₀⁻¹) := by
  have hs : slope₀ ≠ 0 := by unfold slope₀;exact div_ne_zero (neg_ne_zero.mpr
    (pow_ne_zero _ kappa_size.2.2)) (by norm_num)
  have hh := measured.sub (linear (tendsto_const_nhds (x := base+1))
    (tendsto_const_nhds (x := (0:ℂ))) origin)
  have hd := (driven (tendsto_const_nhds (x := base+1))).comp second_time
  rw [add_sub_cancel_left,mul_one] at hd
  rw [sub_zero] at hh
  have ht := hh.div hd hs
  rw [one_div] at ht
  refine ht.congr' ?_
  filter_upwards [hd.eventually_ne hs] with j hj
  simp only [comp_apply,Pi.div_apply] at hj ⊢
  rw [sub_sub_cancel,mul_div_cancel_right₀ _ hj]

end LeanLibrary.FlightTransport
