module

public import LeanLibrary.ComplexDynamics.MirrorLine.Strip

/-! MirrorLine — Timing. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MirrorLine

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

theorem after_escape {c : ℂ} (hc : ‖c‖ ≤ 1) (hz : 2 < ‖z‖) (j : ℕ) :
    2 + (j:ℝ) < ‖(quadraticMap c)^[j] z‖ := by
  induction j with
  | zero => simpa
  | succ j ih =>
    let w := (quadraticMap c)^[j] z
    have hh := norm_sub_norm_le (w^2) (-c)
    rw [sub_neg_eq_add,norm_neg,norm_pow] at hh
    rw [iterate_succ_apply',Nat.cast_succ,quadraticMap]
    change 2 + (j:ℝ) < ‖w‖ at ih
    change 2 + ((j:ℝ)+1) < ‖w^2+c‖
    nlinarith [Nat.cast_nonneg (α := ℝ) j]

theorem bounded_orbit (B : ℝ) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
      ‖param (angle n t)‖ ≤ 1 ∧ ‖(quadraticMap (param (angle n t)))^[n+1] 0‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := TransitBounds.normal B
  have hc : Continuous param := by unfold param CardioidPortrait.cardioidParam turn;fun_prop
  have hs : ‖param 0‖ < 1 := by
    rw [param,CardioidPortrait.cardioidParam,turn_jet.2.1,show (1:ℂ)/2-1^2/4 = 1/4 by norm_num,
      norm_div,norm_one,norm_ofNat]
    norm_num
  have hr : ‖turn 0‖ < 2 := by rw [turn_jet.2.1,norm_one];norm_num
  obtain ⟨r,hr',hh⟩ := Metric.eventually_nhds_iff.mp
    ((hc.continuousAt.norm.eventually (gt_mem_nhds hs)).and
      (turn_jet.2.2.continuousAt.norm.eventually (gt_mem_nhds hr)))
  refine ⟨2*(1/2+27/16*C),by positivity,?_⟩
  filter_upwards [h,PhaseTargets.angle_small B hr'] with n hn hm
  intro t ht
  have hb := mem_closedBall_zero_iff.mpr ht
  obtain ⟨hp,hu⟩ := hh (hm _ hb).1
  refine ⟨hp.le,?_⟩
  rw [orbit_picture,norm_mul]
  apply mul_le_mul hu.le _ (norm_nonneg _) (by norm_num)
  unfold target
  apply le_trans (norm_add_le _ _)
  rw [norm_div,norm_one,norm_ofNat,norm_mul,norm_div,norm_ofNat,norm_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hn _ hb).2 (by norm_num))

/-- Uniform lower bound on the time of any escape for bounded phases,
including those away from the central line. -/
theorem first_possible (B : ℝ) :
    ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ t : ℂ, ‖t‖ ≤ B →
      ∀ k : ℕ, 2 < ‖(quadraticMap (param (angle n t)))^[k] 0‖ → n ≤ k+J := by
  obtain ⟨C,_,h⟩ := bounded_orbit B
  obtain ⟨J,hJ⟩ := exists_nat_gt C
  refine ⟨J,?_⟩
  filter_upwards [h] with n hn
  intro t ht k hk
  by_contra! hlt
  obtain ⟨hc,hu⟩ := hn _ ht
  have hh := after_escape hc hk (n+1-k)
  rw [← iterate_add_apply,show n+1-k+k = n+1 by omega] at hh
  have he : (J:ℝ) ≤ ↑(n+1-k) := Nat.cast_le.mpr (by omega)
  linarith

end LeanLibrary.MirrorLine
