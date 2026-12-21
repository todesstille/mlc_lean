module

public import LeanLibrary.ComplexDynamics.QuadraticClock.Start
public import LeanLibrary.ComplexDynamics.PetalMotion.Result
public import LeanLibrary.ComplexDynamics.PetalLimit.Result

/-! QuadraticClock — Increment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.JointTransit LeanLibrary.IncomingBasin LeanLibrary.HyperbolicComponents
open LeanLibrary.MarkedProjection

variable {f Z : ℂ → ℂ} {z w x : ℂ} {r : ℝ} {n : ℕ}

theorem critical_increment :
    Tendsto (fun n => recPos 0 (n+1) - recPos 0 n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n => ‖recPos 0 n - 1‖) atTop atTop := by
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) (fun n => ?_) tendsto_natCast_atTop_atTop
    have hu := re_le_norm (recPos 0 n - 1)
    rw [sub_re,one_re] at hu
    linarith [standard n]
  have hl := tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp ht)
  rw [← add_zero (1:ℂ)]
  apply (hl.const_add 1).congr
  intro n
  have hs : 1 < (recPos 0 n).re := by linarith [standard n,Nat.cast_nonneg (α := ℝ) n]
  simp only [comp_apply,(step hs).1]
  abel

variable (h : Parametrization Qzero Z)
include h

theorem unit_slope :
    Tendsto (fun n : ℕ => dslope (timer Z) (1+n) (1+(n:ℂ)+1)) atTop (𝓝 1) := by
  apply (critical_increment.comp (tendsto_add_atTop_nat 1)).congr
  intro n
  have hh := LeanLibrary.MovingMark.dslope_identity (timer Z) (1+(n:ℂ)) (1+(n:ℂ)+1)
  rw [add_sub_cancel_left,mul_one,timer_nat h,add_assoc,← Nat.cast_succ,timer_nat h] at hh
  rw [Nat.cast_succ,← add_assoc] at hh
  exact hh.symm

theorem compare_slope (z : ℂ) :
    Tendsto (fun n : ℕ => dslope (timer Z) (1+n) (z+n) -
      dslope (timer Z) (1+n) (1+(n:ℂ)+1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have he : Tendsto (fun n : ℕ => 16*32/((n:ℝ)/2)*‖z-1-1‖) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa [div_eq_mul_inv] using ((tendsto_inv_atTop_zero.comp ht).const_mul (16*32)).mul_const ‖z-1-1‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [ht.eventually (eventually_gt_atTop (3+‖z-1‖))] with n hn
  have hr : 2 < (n:ℝ)/2 := by linarith [norm_nonneg (z-1)]
  have hs : closedBall (1+(n:ℂ)) ((n:ℝ)/2) ⊆ target := by
    intro w hw
    have hu := (re_le_norm (1+(n:ℂ)-w)).trans (show ‖1+(n:ℂ)-w‖ ≤ (n:ℝ)/2 by
      rw [← dist_eq_norm,dist_comm];exact mem_closedBall.mp hw)
    change 1 ≤ w.re
    rw [sub_re,add_re,one_re,natCast_re] at hu
    linarith
  have hg (u) (hu : u ∈ closedBall (1+(n:ℂ)) ((n:ℝ)/2)) :
      ‖timer Z u‖ ≤ 32*((n:ℝ)/2) := by
    have hu' := mem_closedBall.mp hu
    rw [dist_eq_norm] at hu'
    have hh := norm_le_norm_sub_add u (1+(n:ℂ))
    have hb := norm_add_le 1 (n:ℂ)
    rw [norm_one,Complex.norm_natCast] at hb
    linarith [timer_bound h (hs hu)]
  have hw : 1+(n:ℂ)+1 ∈ ball (1+(n:ℂ)) ((n:ℝ)/2/2) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_one]
    linarith
  have hx : z+(n:ℂ) ∈ closedBall (1+(n:ℂ)) ((n:ℝ)/2) := by
    rw [mem_closedBall,dist_eq_norm,add_sub_add_right_eq_sub]
    linarith
  have hh := slope_difference (by linarith) (by norm_num) ((timer_analytic h).mono hs) hg hw hx
  rwa [show z+(n:ℂ)-(1+(n:ℂ)+1) = z-1-1 by abel] at hh

end LeanLibrary.QuadraticClock
