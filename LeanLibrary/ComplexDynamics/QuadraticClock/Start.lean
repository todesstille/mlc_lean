module

public import LeanLibrary.ComplexDynamics.QuadraticClock.Slopes
public import LeanLibrary.ComplexDynamics.PetalMotion.Result
public import LeanLibrary.ComplexDynamics.PetalLimit.Result

/-! QuadraticClock — Start. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.HyperbolicComponents
open LeanLibrary.MarkedProjection

variable {f Z : ℂ → ℂ} {z w x : ℂ} {r : ℝ} {n : ℕ}

def start (Z : ℂ → ℂ) (z : ℂ) := affine 0 (Z z)
def timer (Z : ℂ → ℂ) (z : ℂ) := recPos (start Z z) 0

theorem affine_zero (z : ℂ) : affine 0 z = (27/16)*z + 1/2 := by
  simp [affine,scale,turn]

theorem timer_formula (Z : ℂ → ℂ) (z : ℂ) :
    timer Z z = -((27/16)*Z z)⁻¹ := by
  simp [timer,recPos,centered,start,affine_zero]

variable (h : Parametrization Qzero Z)
include h

theorem timer_analytic : AnalyticOnNhd ℂ (timer Z) target := by
  rw [funext (timer_formula Z)]
  intro z hz
  exact ((analyticAt_const.fun_mul (h.analytic z hz)).inv
    (mul_ne_zero (by norm_num) (h.small _ hz).1)).neg

theorem timer_bound (hz : z ∈ target) : ‖timer Z z‖ ≤ 4*(1+‖z‖) := by
  rw [timer_formula, norm_neg,norm_inv,norm_mul]
  have hb : ‖(27/16:ℂ)‖ = 27/16 := by norm_num
  rw [hb, inv_le_iff_one_le_mul₀ (by have := (h.small _ hz).1;positivity)]
  linarith [(h.ends z hz).1]

theorem iterates (hz : z ∈ target) (n : ℕ) :
    (quadraticMap (1/4))^[n] (start Z z) = start Z (z+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : z+n ∈ target := by
      change 1 ≤ z.re at hz
      change 1 ≤ (z+n).re
      simpa only [add_re,natCast_re] using le_add_of_le_of_nonneg hz
        (Nat.cast_nonneg (α := ℝ) n)
    rw [iterate_succ_apply',ih,Nat.cast_succ,← add_assoc,start,start,← h.add _ hu,
      affine_zero,affine_zero,quadraticMap,Qzero]
    ring

theorem iterates_one (n : ℕ) : (quadraticMap (1/4))^[n+1] 0 = start Z (1+n) := by
  rw [← iterates h (by exact (le_refl (1:ℝ)) : (1:ℂ) ∈ target),iterate_succ_apply]
  congr 1
  norm_num [quadraticMap,start,h.marked,criticalValue,affine_zero]

theorem timer_iterate (hz : z ∈ target) (n : ℕ) :
    timer Z (z+n) = recPos (start Z z) n := by
  simp only [timer,recPos,centered,iterate_zero_apply,iterates h hz]

theorem timer_nat (n : ℕ) : timer Z (1+n) = recPos 0 (n+1) := by
  simp only [timer,recPos,centered,iterate_zero_apply,iterates_one h]

end LeanLibrary.QuadraticClock
