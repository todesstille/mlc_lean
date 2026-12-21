module

public import LeanLibrary.ComplexDynamics.LiftPassage.Rough

/-! The time estimate prevents an early encounter with the next pole. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.LiftPassage

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam

variable {z w a s : ℂ} {D R ε ρ : ℝ} {h : ℂ → ℂ}

variable {W : ℂ → ℂ} {n : ℕ} {u : ℕ → ℂ} {k : ℤ}

variable {v b : ℂ}

def surcharge : ℝ := 10^12 * (Real.log (10^12) + 2 + 3*Real.pi)

theorem log_cost (hv : 1 ≤ ‖v‖) :
    10^12 * ‖Complex.log v‖ ≤ ‖v‖ + 10^12 * (Real.log (10^12) + Real.pi) := by
  have hp : 0 < ‖v‖ := by linarith
  have he := Real.log_le_sub_one_of_pos (div_pos hp (by norm_num : (0:ℝ) < 10^12))
  rw [Real.log_div hp.ne' (by norm_num)] at he
  have hu := norm_le_abs_re_add_abs_im (Complex.log v)
  rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg hv)] at hu
  have ha : |v.arg| ≤ Real.pi := abs_le.mpr ⟨(neg_pi_lt_arg _).le,arg_le_pi _⟩
  norm_num at he ⊢
  linarith

theorem near_period_time (hb : ‖b‖ ≤ 10^12) (hv : 1 ≤ ‖v-a⁻¹‖)
    (hu : 2*‖v-a⁻¹‖ ≤ ‖a⁻¹‖) :
    ‖time b a v - v‖ ≤ ‖v-a⁻¹‖ + surcharge := by
  have hl := norm_sub_norm_le a⁻¹ v
  rw [norm_sub_rev] at hl
  have ht := norm_sub_norm_le v a⁻¹
  have he := log_ratio (z := v) (w := a⁻¹) (L := 2) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hc := log_cost (v := a⁻¹-v) (by rwa [norm_sub_rev])
  rw [norm_sub_rev] at hc
  rw [time,sub_sub_cancel_left,norm_neg,norm_mul,add_sub_right_comm]
  refine (mul_le_mul hb (norm_add_le _ _) (norm_nonneg _) (by norm_num)).trans ?_
  unfold surcharge
  linarith

def reserve (R D : ℝ) : ℝ :=
  max loss (4*D + surcharge + totalBound + startBound R + 3)

theorem reserve_pos (R D : ℝ) : 0 < reserve R D :=
  loss_pos.trans_le (le_max_left _ _)

theorem ahead (m : Control h a R ρ W) (c : Chain h a W z u n) (b : Range a R D)
    (hn : (n:ℝ)+reserve R D ≤ a⁻¹.re) (hv : 1 ≤ ‖u n-a⁻¹‖) :
    2*D ≤ ‖u n-a⁻¹‖ ∧ clear (a⁻¹-u n) := by
  refine no_obstruction b ?_
  intro hx
  have hn' : (n:ℝ) ≤ a⁻¹.re := by linarith [reserve_pos R D]
  obtain ⟨hp,ht⟩ := (rough m c).obstruction_size b hn' hx
  have hu := near_period_time (coefficient_bound m.input) hv hp
  have he := m.absolute_time c hn' ht
  have hl := (abs_le.mp ((abs_re_le_norm _).trans hu)).1
  have hr := (abs_le.mp ((abs_re_le_norm _).trans he)).2
  simp only [sub_re,add_re,natCast_re] at hl hr
  have hb : 4*D + surcharge + totalBound + startBound R + 3 ≤ reserve R D := le_max_right _ _
  unfold obstruction at hx
  linarith [(abs_le.mp (re_strip c.mem)).2]

end LeanLibrary.LiftPassage
