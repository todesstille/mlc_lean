module

public import LeanLibrary.ComplexDynamics.LiftDrift.Step

/-! Telescoping inverse-square errors along monotone crossings. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftDrift

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.LiftSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {x y : ℝ} {n : ℕ}

def scale (x : ℝ) : ℝ := x/(1+|x|)

theorem scale_bound (x : ℝ) : |scale x| ≤ 1 := by
  rw [scale,abs_div,abs_of_pos (by positivity : 0 < 1+|x|),div_le_iff₀ (by positivity)]
  linarith

theorem scale_change (h : x ≤ y) :
    (y-x)/((1+|x|)*(1+|y|)) ≤ scale y-scale x := by
  unfold scale
  have he : x*|y| ≤ y*|x| := by
    rcases le_total x 0 with hx|hx
    · rcases le_total y 0 with hy|hy
      · rw [abs_of_nonpos hx,abs_of_nonpos hy]; linarith
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hx (abs_nonneg _))
        (mul_nonneg hy (abs_nonneg _))
    rw [abs_of_nonneg hx,abs_of_nonneg (hx.trans h),mul_comm]
  field_simp
  linarith

theorem scale_step (h : 1/2 ≤ y-x) (hs : y-x ≤ 2) (hw : 1 ≤ ‖w‖) (hx : |x| ≤ ‖w‖) :
    (‖w‖⁻¹)^2 ≤ 16*(scale y-scale x) := by
  have hy : |y| ≤ ‖w‖+2 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have ht := mul_le_mul (by linarith : 1+|x| ≤ 2*‖w‖) (by linarith : 1+|y| ≤ 4*‖w‖)
    (by positivity) (by positivity)
  have hn : 0 < ‖w‖ := by linarith
  have hu := div_le_div₀ (by linarith : 0 ≤ y-x) h (by positivity : 0 < (1+|x|)*(1+|y|)) ht
  exact le_trans (le_of_eq (show (‖w‖⁻¹)^2 = 16*((1/2)/(2*‖w‖*(4*‖w‖))) by field_simp; ring))
    (mul_le_mul_of_nonneg_left ((hu).trans (scale_change (by linarith))) (by norm_num))

theorem square_sum {v : ℕ → ℂ} {f : ℕ → ℝ}
    (hs : ∀ i < n, 1/2 ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ 2)
    (hb : ∀ i < n, 1 ≤ ‖v i‖ ∧ |f i| ≤ ‖v i‖) :
    ∑ i ∈ Finset.range n, (‖v i‖⁻¹)^2 ≤ 32 := by
  have he (i : ℕ) (hi : i ∈ Finset.range n) :
      (‖v i‖⁻¹)^2 ≤ 16*(scale (f (i+1))-scale (f i)) := by
    rw [Finset.mem_range] at hi
    exact scale_step (hs i hi).1 (hs i hi).2 (hb i hi).1 (hb i hi).2
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.mul_sum,Finset.sum_range_sub (fun i => scale (f i))]
  linarith [le_abs_self (scale (f n)),neg_le_abs (scale (f 0)),scale_bound (f 0),scale_bound (f n)]

theorem rate_sum {v : ℕ → ℂ}
    (hs : ∀ i < n, 1/2 ≤ (v (i+1)).re-(v i).re ∧ (v (i+1)).re-(v i).re ≤ 2)
    (hb : ∀ i < n, 1 ≤ ‖v i‖ ∧ 1 ≤ ‖v i-a⁻¹‖) :
    ∑ i ∈ Finset.range n, rate a (v i) ≤ n*‖a‖+64 := by
  have hl := square_sum (v := v) (f := fun i => (v i).re) hs
    (fun i hi => ⟨(hb i hi).1,abs_re_le_norm _⟩)
  have hr := square_sum (v := fun i => v i-a⁻¹) (f := fun i => (v i-a⁻¹).re)
    (n := n) (by intro i hi; simpa only [sub_re,sub_sub_sub_cancel_right] using hs i hi)
    (fun i hi => ⟨(hb i hi).2,abs_re_le_norm _⟩)
  simp only [rate,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith

structure Safe (a w : ℂ) : Prop where
  free : corridor a w
  dist_zero : precision ≤ ‖w‖
  dist_next : precision ≤ ‖w-a⁻¹‖
  left : clear w
  right : clear (a⁻¹-w)

theorem real_step (he : ‖error (liftMap h a) w‖ ≤ 1/4) :
    1/2 ≤ (liftMap h a w).re-w.re ∧ (liftMap h a w).re-w.re ≤ 2 := by
  have ht := abs_le.mp ((abs_re_le_norm _).trans he)
  simp only [error,sub_re,add_re,one_re] at ht
  constructor <;> linarith

theorem travel {v : ℕ → ℂ} (hi : Input h a) (hu : precision*‖a‖ ≤ 1)
    (hv : ∀ i < n, v (i+1) = liftMap h a (v i))
    (hs : ∀ i < n, Safe a (v i)) (he : ∀ i < n, ‖error (liftMap h a) (v i)‖ ≤ 1/4) :
    ‖time (coefficient h a) a (v n) - time (coefficient h a) a (v 0) - n‖ ≤
      timeBound*(n*‖a‖+64) := by
  let f := fun i => time (coefficient h a) a (v i)
  have ht (i : ℕ) (hx : i ∈ Finset.range n) :
      ‖f (i+1)-f i-1‖ ≤ timeBound*rate a (v i) := by
    have hh := Finset.mem_range.mp hx
    obtain ⟨hc,hl,hr,hl',hr'⟩ := hs i hh
    unfold f
    rw [hv i hh]
    exact time_step hi hc hu hl hr hl' hr' (he i hh)
  have hb := (norm_sum_le _ _).trans (Finset.sum_le_sum ht)
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,mul_one,← Finset.mul_sum] at hb
  apply hb.trans
  refine mul_le_mul_of_nonneg_left (rate_sum (v := v) ?_ ?_) (by norm_num [timeBound])
  · intro i hx
    rw [hv i hx]
    exact real_step (he i hx)
  · intro i hx
    obtain ⟨_,hl,hr,_⟩ := hs i hx
    exact ⟨by linarith [precision_large],by linarith [precision_large]⟩

end LeanLibrary.LiftDrift
