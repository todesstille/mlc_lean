module

public import LeanLibrary.ComplexDynamics.TransitOrigin.Second

/-! TransitOrigin — Phase. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitOrigin

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

def base : ℂ := -kappa/2

def realMultiplier (n : ℕ) := 1 + 2 * (speed n : ℂ) * I

def realAngle (n : ℕ) := log (realMultiplier n) / kappa

def realPhase (n : ℕ) := (n:ℂ) - (realAngle n)⁻¹

theorem on_real_line : base.im = -Real.pi := by simp [base,kappa];ring

theorem real_angle_limit : Tendsto realAngle atTop (𝓝 0) := by
  have hh : Tendsto realMultiplier atTop (𝓝 1) := by
    unfold realMultiplier
    simpa using (((continuous_ofReal.tendsto 0 |>.comp speed_zero).const_mul
      (2:ℂ)).mul_const I).const_add 1
  unfold realAngle
  simpa [comp_def] using
    (((Complex.hasDerivAt_log one_mem_slitPlane).continuousAt.tendsto.comp hh).div_const kappa)

theorem real_turn (n : ℕ) : turn (realAngle n) = realMultiplier n := by
  have hn : realMultiplier n ≠ 0 := by
    intro he
    have hh := congrArg Complex.re he
    simp [realMultiplier] at hh
  rw [realAngle,turn,mul_div_cancel₀ _ kappa_size.2.2,Complex.exp_log hn]

theorem phase_formula (hn : 0 < n) :
    realPhase n = -second (realAngle n) / first (realAngle n) := by
  have hk := kappa_size.2.2
  have h₁ : (n:ℂ) * (realAngle n * first (realAngle n)) = kappa := by
    rw [first_eq,real_turn,realMultiplier,speed,kappa]
    push_cast
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [add_sub_cancel_left]
    field_simp
  have h₂ := mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp (h₁ ▸ hk :
    (n:ℂ) * (realAngle n * first (realAngle n)) ≠ 0)).2)
  unfold realPhase
  field_simp [h₂.1,h₂.2]
  linear_combination h₁ + second_eq (realAngle n)

theorem phase_limit : Tendsto realPhase atTop (𝓝 base) := by
  have hk := kappa_size.2.2
  have hh := (((first_analytic.dslope 0).continuousAt.tendsto.comp real_angle_limit).neg.div
    (first_analytic.continuousAt.tendsto.comp real_angle_limit) (first_zero ▸ hk : first 0 ≠ 0))
  change Tendsto _ _ (𝓝 (-second 0 / first 0)) at hh
  rw [first_zero,second_zero,show -(kappa^2/2)/kappa = base by unfold base;field_simp] at hh
  exact hh.congr' ((eventually_gt_atTop 0).mono fun _ hn => (phase_formula hn).symm)

end LeanLibrary.TransitOrigin
