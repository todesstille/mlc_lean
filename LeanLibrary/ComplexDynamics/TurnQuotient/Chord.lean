module

public import LeanLibrary.ComplexDynamics.FullTurnShadow.Result

/-! Uniform chord estimates and signed near-resonant parameters. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TurnQuotient

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.LogarithmicRotation
variable {s z a b : ℂ}

def chord := dslope turn 0

theorem chord_identity (z : ℂ) : z * chord z = turn z - 1 := by
  simpa [chord,smul_eq_mul,turn_jet.2.1] using sub_smul_dslope turn 0 z

theorem chord_nz (hz : ‖z‖ < 1) : chord z ≠ 0 := by
  have hk : kappa ≠ 0 := by
    unfold kappa
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  intro h
  have ht := chord_identity z
  rw [h,mul_zero] at ht
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp ht.symm)
  have he : z = (j:ℂ) := mul_left_cancel₀ hk (hj.trans (mul_comm _ _))
  have hj' : j = 0 := by
    by_contra hn
    rw [he,Complex.norm_intCast] at hz
    exact (not_le.mpr hz) (by exact_mod_cast Int.one_le_abs hn)
  rw [he,hj',Int.cast_zero,chord,dslope_same,turn_jet.2.2.deriv] at h
  exact hk h

theorem add_turn (a b : ℂ) : turn (a+b) = turn a * turn b := by
  unfold turn
  rw [mul_add,Complex.exp_add]

theorem powers (a : ℂ) (i : ℕ) : turn (i*a) = turn a ^ i := by
  unfold turn
  rw [mul_left_comm,Complex.exp_nat_mul]

theorem minus_turn (a : ℂ) : turn (-a) = (turn a)⁻¹ := by
  unfold turn
  rw [mul_neg,Complex.exp_neg]

theorem turns_nz (a : ℂ) : turn a ≠ 0 := Complex.exp_ne_zero _

end LeanLibrary.TurnQuotient
