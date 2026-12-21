module

public import LeanLibrary.ComplexDynamics.LiftSeam.Descent

/-! The ends of the strip in the dynamical plane for either orientation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftSeam

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {F W : ℂ → ℂ}

theorem phase_estimate (ha : sector a) (hf : Fundamental F W R ρ) (hr : ρ ≤ 1/32)
    (hz : z ∈ strip) (ht : 8*(|R|+3) ≤ |z.im|) :
    |(a*W z).im - a.re*z.im| ≤ |a.re*z.im|/2 := by
  have hd := mem_closedBall.mp (hf.displacement z hz)
  rw [dist_eq_norm] at hd
  have he : ‖W z-z‖ ≤ |R| + (3+|z.im|)/32 := by
    have hu := norm_sub_le (W z - (R+z)) (-(R:ℂ))
    rw [show W z - ((R:ℂ)+z) - -(R:ℂ) = W z-z by ring,norm_neg,norm_real,Real.norm_eq_abs] at hu
    have hc := mul_le_mul_of_nonneg_right hr (weight_pos z).le
    unfold weight at hc hd
    linarith [re_strip hz,norm_le_abs_re_add_abs_im z]
  have hu : ‖a‖ ≤ 2*|a.re| := by linarith [ha.2,norm_le_abs_re_add_abs_im a]
  have hb : |(a*W z).im - a.re*z.im| ≤ ‖a‖ * ‖W z-z‖ + |a.im| * |z.re| := by
    rw [show (a*W z).im - a.re*z.im = (a*(W z-z)).im + a.im*z.re by
      rw [mul_sub,sub_im,mul_im a z]; ring,← abs_mul,← norm_mul]
    exact (abs_add_le _ _).trans (add_le_add_left (abs_im_le_norm _) _)
  rw [abs_mul]
  refine hb.trans ((add_le_add (mul_le_mul hu he (norm_nonneg _) (by positivity))
    (mul_le_mul ha.2 (re_strip hz) (abs_nonneg _) (abs_nonneg _))).trans ?_)
  linarith [abs_nonneg a.re,mul_le_mul_of_nonneg_left ht (abs_nonneg a.re),
    mul_nonneg (abs_nonneg a.re) (abs_nonneg z.im)]

variable {ι : Type*} {l : Filter ι} {u : ι → ℂ}

theorem upper_projection (s : ℂ) (ht : Tendsto (fun i => (a*u i).im) l atTop) :
    Tendsto (fun i => tau a s (u i)) l (𝓝 0) := by
  have hu : Tendsto (fun i => ‖CylinderProjection.factor a (u i)‖) l atTop := by
    simp only [factor_size,endScale]
    exact Real.tendsto_exp_atTop.comp (ht.const_mul_atTop (by positivity : 0 < 2*Real.pi))
  have hd : Tendsto (fun i => ‖1-CylinderProjection.factor a (u i)‖) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hu.eventually (eventually_ge_atTop (b+1))] with i hi
    have he := norm_sub_norm_le (CylinderProjection.factor a (u i)) 1
    rw [norm_one,norm_sub_rev] at he
    linarith
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [tau,norm_div]
  exact tendsto_const_nhds.div_atTop hd

theorem lower_projection (s : ℂ) (ht : Tendsto (fun i => (a*u i).im) l atBot) :
    Tendsto (fun i => tau a s (u i)) l (𝓝 s) := by
  have hu : Tendsto (fun i => CylinderProjection.factor a (u i)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [factor_size,endScale]
    exact Real.tendsto_exp_atBot.comp (ht.const_mul_atBot (by positivity : 0 < 2*Real.pi))
  simpa only [tau,sub_zero,div_one] using!
    (tendsto_const_nhds (x := s)).div (hu.const_sub 1) (by simp)

theorem projected_ends (ha : sector a) (hf : Fundamental F W R ρ) (hr : ρ ≤ 1/32)
    (s : ℂ) (hs : ∀ᶠ i in l, u i ∈ strip) :
    (Tendsto (fun i => a.re*(u i).im) l atTop → Tendsto (fun i => tau a s (W (u i))) l (𝓝 0)) ∧
    (Tendsto (fun i => a.re*(u i).im) l atBot → Tendsto (fun i => tau a s (W (u i))) l (𝓝 s)) := by
  let L := 8*(|R|+3)
  have he {v : ℂ} (hv : v ∈ strip) (ht : |a.re| * L < |a.re*v.im|) :=
    phase_estimate ha hf hr hv (le_of_not_gt fun hlt => by
      rw [abs_mul] at ht
      exact ht.not_ge (mul_le_mul_of_nonneg_left hlt.le (abs_nonneg _)))
  constructor
  · intro ht
    apply upper_projection
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hs,ht.eventually (eventually_gt_atTop (|a.re| * L)),
      ht.eventually (eventually_ge_atTop (2*b))] with i hi h₁ h₂
    have hp : 0 ≤ a.re*(u i).im := le_trans (by unfold L; positivity) h₁.le
    have hu := he hi (h₁.trans_le (le_abs_self _))
    rw [abs_of_nonneg hp,abs_le] at hu
    linarith
  · intro ht
    apply lower_projection
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hs,ht.eventually (eventually_lt_atBot (-(|a.re| * L))),
      ht.eventually (eventually_le_atBot (2*b))] with i hi h₁ h₂
    have hp : a.re*(u i).im ≤ 0 := le_trans h₁.le (neg_nonpos.mpr (by unfold L; positivity))
    have hu := he hi ((lt_neg.mp h₁).trans_le (neg_le_abs _))
    rw [abs_of_nonpos hp,abs_le] at hu
    linarith

end LeanLibrary.LiftSeam
