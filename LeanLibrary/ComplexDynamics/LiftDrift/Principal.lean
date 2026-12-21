module

public import LeanLibrary.ComplexDynamics.LiftDrift.Taylor

/-! The principal part of the cylinder projection at each pole. -/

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

def residue (h : ℂ → ℂ) (a : ℂ) : ℂ := fixedPt h a / (kappa*a)

def coefficient (h : ℂ → ℂ) (a : ℂ) : ℂ := deriv (increment h a) 0 * residue h a

theorem residue_bound (hi : Input h a) : ‖residue h a‖ ≤ 20 := by
  rw [residue,norm_div,norm_mul,div_le_iff₀
    (mul_pos (norm_pos_iff.mpr kappa_size.2.2) (norm_pos_iff.mpr hi.nonzero))]
  linarith [hi.upper,mul_le_mul_of_nonneg_right kappa_size.1.le (norm_nonneg a)]

theorem coefficient_bound (hi : Input h a) : ‖coefficient h a‖ ≤ 10^12 := by
  have hb := derivative_bound (increment_analytic hi) (fun _ hx => increment_bounded hi hx)
    (show (0:ℂ) ∈ LiftBounds.inner from mem_closedBall_self (by norm_num [radius]))
  rw [coefficient,norm_mul]
  exact (mul_le_mul hb (residue_bound hi) (norm_nonneg _) end_constants.1.le).trans
    (by norm_num [cauchyBound])

theorem exp_quotient {x : ℂ} (hn : x ≠ 0) (hx : ‖x‖ ≤ 1/2) :
    ‖(1-Complex.exp (-x))⁻¹ - x⁻¹‖ ≤ 2 := by
  have hp := norm_pos_iff.mpr hn
  have he : ‖x-(1-Complex.exp (-x))‖ ≤ ‖x‖^2 := by
    have hu := Complex.norm_exp_sub_one_sub_id_le (x := -x) (by rw [norm_neg]; linarith)
    rw [norm_neg] at hu
    rwa [show x-(1-Complex.exp (-x)) = Complex.exp (-x)-1- -x by ring]
  have hl : ‖x‖/2 ≤ ‖1-Complex.exp (-x)‖ := by
    nlinarith [norm_sub_norm_le x (1-Complex.exp (-x))]
  have hd : 0 < ‖1-Complex.exp (-x)‖ := by linarith
  rw [inv_sub_inv (norm_pos_iff.mp hd) hn,norm_div,norm_mul,div_le_iff₀ (mul_pos hd hp)]
  exact he.trans (by nlinarith)

theorem projection_principal (hi : Input h a) (hw : w ≠ 0)
    (hn : ‖a‖*‖w‖ ≤ 1/32) :
    ‖tau a (fixedPt h a) w - residue h a / w‖ ≤ 120*‖a‖ := by
  have he := exp_quotient (mul_ne_zero (mul_ne_zero kappa_size.2.2 hi.nonzero) hw)
    (by rw [norm_mul,norm_mul,mul_assoc]
        nlinarith [kappa_size.2.1,norm_nonneg kappa])
  unfold tau CylinderProjection.factor residue
  rw [neg_mul,neg_mul,div_div,div_eq_mul_inv,div_eq_mul_inv,← mul_sub,norm_mul]
  exact (mul_le_mul hi.upper he (norm_nonneg _) (by positivity)).trans (by linarith)

end LeanLibrary.LiftDrift
