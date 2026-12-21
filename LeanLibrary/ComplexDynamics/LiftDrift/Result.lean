module

public import LeanLibrary.ComplexDynamics.LiftDrift.Summation

/-! Cancellation of the logarithmic drift between bounded entry and exit sections. -/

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

variable {v b : ℂ} {n : ℕ} {L : ℝ}

theorem log_ratio (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) (hl : ‖z‖ ≤ L*‖w‖) (hu : ‖w‖ ≤ L*‖z‖) :
    ‖Complex.log z - Complex.log w‖ ≤ L + 2*Real.pi := by
  have he : |Real.log ‖z‖ - Real.log ‖w‖| ≤ L := by
    have ha := Real.log_le_sub_one_of_pos (div_pos hz hw)
    have hb := Real.log_le_sub_one_of_pos (div_pos hw hz)
    rw [Real.log_div hz.ne' hw.ne'] at ha
    rw [Real.log_div hw.ne' hz.ne'] at hb
    rw [abs_le]
    constructor <;> linarith [(div_le_iff₀ hw).mpr hl,(div_le_iff₀ hz).mpr hu]
  apply (norm_le_abs_re_add_abs_im _).trans
  rw [sub_re,Complex.log_re,Complex.log_re,sub_im,Complex.log_im,Complex.log_im]
  exact add_le_add he (abs_le.mpr (by
    constructor <;> linarith [Complex.arg_le_pi z,Complex.arg_le_pi w,Complex.neg_pi_lt_arg z,Complex.neg_pi_lt_arg w]))

theorem log_gate (hp : 2*L ≤ ‖a⁻¹‖) (hw : 1 ≤ ‖w‖) (hu : ‖w‖ ≤ L) :
    ‖Complex.log w + Complex.log (a⁻¹-w) - Complex.log a⁻¹‖ ≤ L+2+4*Real.pi := by
  have hl : ‖a⁻¹‖-‖w‖ ≤ ‖a⁻¹-w‖ := norm_sub_norm_le _ _
  have hn := norm_sub_le a⁻¹ w
  have hb := log_ratio (z := a⁻¹-w) (w := a⁻¹) (L := 2)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hc : ‖Complex.log w‖ ≤ L+2*Real.pi := by
    simpa using log_ratio (z := w) (w := 1) (L := L) (by linarith)
      (by simp) (by simpa) (by rw [norm_one]; nlinarith)
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans (by linarith)

theorem departure (hp : 2*L ≤ ‖a⁻¹‖) (hw : 1 ≤ ‖w‖) (hu : ‖w‖ ≤ L)
    (hb : ‖b‖ ≤ 10^12) : ‖time b a w‖ ≤ L + 10^12*(L+2+4*Real.pi) := by
  unfold time
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add hu (mul_le_mul hb (log_gate hp hw hu) (norm_nonneg _) (by norm_num))

theorem arrival (hp : 2*L ≤ ‖a⁻¹‖) (hw : 1 ≤ ‖w-a⁻¹‖) (hu : ‖w-a⁻¹‖ ≤ L)
    (hb : ‖b‖ ≤ 10^12) : ‖time b a w-a⁻¹‖ ≤ L + 10^12*(L+2+4*Real.pi) := by
  rw [norm_sub_rev] at hw hu
  have he := log_gate hp hw hu
  rw [sub_sub_cancel,add_comm] at he
  rw [time,sub_right_comm]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_sub_rev w]
  exact add_le_add hu (mul_le_mul hb he (norm_nonneg _) (by norm_num))

def gateBound (L : ℝ) : ℝ := 2*(L + 10^12*(L+2+4*Real.pi)) + 68*timeBound

/-- An orbit entering and leaving through bounded sections on opposite
sides of one period has bounded complex timing error, uniformly in the angle. -/
theorem crossing {u : ℕ → ℂ} (hi : Input h a) (hu : precision*‖a‖ ≤ 1)
    (hv : ∀ i < n, u (i+1) = liftMap h a (u i))
    (hs : ∀ i < n, Safe a (u i)) (he : ∀ i < n, ‖error (liftMap h a) (u i)‖ ≤ 1/4)
    (hp : 2*L ≤ ‖a⁻¹‖) (h₀ : 1 ≤ ‖u 0‖) (h₁ : ‖u 0‖ ≤ L)
    (h₂ : 1 ≤ ‖u n-a⁻¹‖) (h₃ : ‖u n-a⁻¹‖ ≤ L) :
    ‖a⁻¹-(n:ℂ)‖ ≤ gateBound L := by
  have hm : (n:ℝ)*(1/2) ≤ (u n).re - (u 0).re := by
    have hh := Finset.sum_le_sum (s := Finset.range n) (f := fun _ => (1/2:ℝ))
      (g := fun i => (u (i+1)).re - (u i).re) (by
        intro i hx
        have h := Finset.mem_range.mp hx
        rw [hv i h]
        exact (real_step (he i h)).1)
    simpa only [Finset.sum_range_sub (fun i => (u i).re),Finset.sum_const,Finset.card_range,
      nsmul_eq_mul] using hh
  have ht : (n:ℝ) ≤ 4*‖a⁻¹‖ := by
    have hr := (abs_le.mp (abs_re_le_norm (u n-a⁻¹))).2
    rw [sub_re] at hr
    linarith [(abs_le.mp (abs_re_le_norm (u 0))).1,(abs_le.mp (abs_re_le_norm a⁻¹)).2]
  have hn := mul_le_mul_of_nonneg_right ht (norm_nonneg a)
  rw [norm_inv,mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi.nonzero),mul_one] at hn
  have hd := travel hi hu hv hs he
  have ha := arrival hp h₂ h₃ (coefficient_bound hi)
  have hb := departure hp h₀ h₁ (coefficient_bound hi)
  let f := time (coefficient h a) a
  have hc : ‖f (u n)-f (u 0)-n‖ ≤ timeBound*(n*‖a‖+64) := hd
  rw [show a⁻¹-(n:ℂ) = (f (u n)-f (u 0)-n)+f (u 0) - (f (u n)-a⁻¹) by ring]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (le_refl _)).trans ?_)
  unfold gateBound
  have hw := mul_le_mul_of_nonneg_left hn (by norm_num [timeBound] : 0 ≤ timeBound)
  unfold f at *
  linarith

end LeanLibrary.LiftDrift
