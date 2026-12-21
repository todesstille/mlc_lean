module

public import LeanLibrary.ComplexDynamics.LiftDrift.Result

/-! Averaging a holomorphic time error along a vertical seam. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeamTime

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {f : ℂ → ℂ} {u t M K L : ℝ}

open MeasureTheory

def average (f : ℂ → ℂ) (t : ℝ) := ∫ x : ℝ in 0..1, f (vertical x t)

theorem inside {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (t : ℝ) : vertical x t ∈ strip := by
  simp only [strip,mem_ofPred_eq,vertical_re]
  constructor <;> linarith [hx.1,hx.2]

theorem average_close (ha : DifferentiableOn ℂ f strip) (hd : ∀ z ∈ strip, ‖deriv f z‖ ≤ L)
    (hz : z ∈ strip) : ‖average f z.im - f z‖ ≤ 3*L := by
  have hn := (norm_nonneg _).trans (hd z hz)
  have hc : ContinuousOn (fun x => f (vertical x z.im)) (Icc (0:ℝ) 1) :=
    ha.continuousOn.comp (by unfold vertical; fun_prop) (fun _ hx => inside hx _)
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have he (x : ℝ) (hx : x ∈ uIoc (0:ℝ) 1) : ‖f (vertical x z.im) - f z‖ ≤ 3*L := by
    rw [uIoc_of_le zero_le_one] at hx
    have hu : ‖vertical x z.im - z‖ ≤ 3 := by
      apply (norm_le_abs_re_add_abs_im _).trans
      rw [sub_re,sub_im,vertical_re,vertical_im,sub_self,abs_zero,add_zero,abs_le]
      obtain ⟨hl,hr⟩ := hz
      constructor <;> linarith [hx.1,hx.2]
    exact (strip_convex.norm_image_sub_le_of_norm_deriv_le
      (fun _ hw => ha.differentiableAt (strip_open.mem_nhds hw)) hd hz
      (inside ⟨hx.1.le,hx.2⟩ _)).trans (by rw [mul_comm]; gcongr)
  have ht := intervalIntegral.norm_integral_le_of_norm_le_const he
  rwa [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    sub_zero,one_smul,abs_one,mul_one] at ht

theorem average_jump (ha : DifferentiableOn ℂ f strip) (u t : ℝ) :
    average f t - average f u =
      I * ∫ y : ℝ in u..t, (f (vertical 1 y) - f (vertical 0 y)) := by
  have hi (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable (fun y => f (vertical x y)) volume u t := by
    have hc : Continuous (fun y => f (vertical x y)) := continuous_iff_continuousAt.mpr fun y =>
      (ha.continuousOn.continuousAt (strip_open.mem_nhds (inside hx y))).comp
        (f := vertical x) (by unfold vertical; fun_prop)
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi 1 ⟨zero_le_one,le_rfl⟩) (hi 0 ⟨le_rfl,zero_le_one⟩)]
  have he := integral_boundary_rect_eq_zero_of_differentiableOn f (vertical 0 u) (vertical 1 t)
    (ha.mono (by
      intro z hz
      rw [mem_reProdIm,vertical_re,vertical_re,uIcc_of_le zero_le_one] at hz
      simpa only [vertical,re_add_im] using! inside hz.1 z.im))
  simp only [vertical_re,vertical_im,smul_eq_mul] at he
  unfold average vertical
  linear_combination -he

theorem average_estimate (ha : DifferentiableOn ℂ f strip) (hk : 0 ≤ K)
    (hj : ∀ t : ℝ, ‖f (vertical 1 t) - f (vertical 0 t)‖ ≤ K*(M+1/(1+t^2)))
    (hu : u ≤ t) : ‖average f t - average f u‖ ≤ K*((t-u)*M+Real.pi) := by
  have hc : Continuous (fun t : ℝ => 1/(1+t^2)) :=
    continuous_const.div (by fun_prop) (by intro; positivity)
  have he := hc.intervalIntegrable (μ := volume) u t
  have hi := ((intervalIntegrable_const (c := M)).add he).const_mul K
  rw [average_jump ha,norm_mul,norm_I,one_mul]
  apply (intervalIntegral.norm_integral_le_of_norm_le hu (ae_of_all _ fun x _ => hj x) hi).trans
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const he,
    intervalIntegral.integral_const,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => Real.hasDerivAt_arctan x) he,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (by
    linarith [Real.arctan_lt_pi_div_two t,Real.neg_pi_div_two_lt_arctan u]) hk

theorem vertical_bound (ha : DifferentiableOn ℂ f strip) (hd : ∀ z ∈ strip, ‖deriv f z‖ ≤ L)
    (hk : 0 ≤ K) (hj : ∀ t : ℝ, ‖f (vertical 1 t) - f (vertical 0 t)‖ ≤ K*(M+1/(1+t^2)))
    (hz : z ∈ strip) (hw : w ∈ strip) :
    ‖f z - f w‖ ≤ 6*L + K*(|z.im-w.im| * M+Real.pi) := by
  have he : ‖average f z.im - average f w.im‖ ≤ K*(|z.im-w.im| * M+Real.pi) := by
    rcases le_total w.im z.im with ht|ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht)]
      exact average_estimate ha hk hj ht
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
      exact average_estimate ha hk hj ht
  have hu := average_close ha hd hz
  rw [norm_sub_rev] at hu
  linarith [average_close ha hd hw,norm_sub_le_norm_sub_add_norm_sub (f z) (average f z.im) (f w),
    norm_sub_le_norm_sub_add_norm_sub (average f z.im) (average f w.im) (f w)]

end LeanLibrary.SeamTime
