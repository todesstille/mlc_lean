module

public import LeanLibrary.ComplexDynamics.CriticalInverse.Range

/-! An explicit disk in the source domain and control of the principal inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalInverse

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement LeanLibrary.CylinderLift
open LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting LeanLibrary.LiftPassage LeanLibrary.SeamTime
open LeanLibrary.CriticalTransit LeanLibrary.CriticalOrbit LeanLibrary.MarkedStrip
open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.NormalizedTransit
open LeanLibrary.RegularOrbit LeanLibrary.TiltedFatou LeanLibrary.OrbitComparison LeanLibrary.AttractingSector LeanLibrary.AbelSampling

variable {f h Y X W Z U V : ℂ → ℂ} {z w a b t x y u v : ℂ} {D R B ρ ε : ℝ} {n N M J : ℕ}

theorem ellipse_small (hz : z ∈ ellipse) : ‖z‖ < 2 := by
  change ((z.re+0.18)/1.24)^2+(z.im/1.04)^2 ≤ 1 at hz
  have hh : z.re^2+z.im^2 < 4 := by
    linarith [sq_nonneg (z.re+0.36),sq_nonneg z.im,sq_nonneg (z.re+0.18),
      show (z.re+0.18)^2+z.im^2 ≤ 1.24^2 by
        linear_combination 1.24^2 * hz + ((1.24/1.04)^2-1) * (sq_nonneg z.im)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2),← normSq_eq_norm_sq,normSq_apply]
  nlinarith

theorem half_disk : ball (0:ℂ) (1/2) ⊆ domainV := by
  intro z hz
  by_cases hn : z = 0
  · exact Or.inl hn
  let s := Complex.sqrt (1+z)
  have he : s^2 = 1+z := Complex.sq_sqrt _
  have hs : s-1 ≠ 0 := by
    intro ht
    rw [sub_eq_zero.mp ht,one_pow] at he
    exact hn (add_eq_left.mp he.symm)
  have hm : 1 ≤ ‖s+1‖ := by
    have hh := re_le_norm (s+1)
    rw [add_re,one_re] at hh
    linarith [show 0 ≤ s.re from Complex.sqrt_re_nonneg _]
  have ht : ‖s-1‖ < 1/2 := by
    have hl := mem_ball_zero_iff.mp hz
    rw [show z = (s-1)*(s+1) by linear_combination -he,norm_mul] at hl
    exact lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _) hm) hl
  let w := -(s+1)/(s-1)
  have hw : w ∉ ellipse := by
    intro hc
    have hb := ellipse_small hc
    rw [show w = -(s+1)/(s-1) from rfl,norm_div,norm_neg,
      div_lt_iff₀ (norm_pos_iff.mpr hs)] at hb
    linarith
  refine Or.inr ⟨w,hw,?_⟩
  have h1 : 1+w = -2/(s-1) := by unfold w; field_simp;ring
  rw [L,h1]
  unfold w
  field_simp
  linear_combination 4*he

/-- The cut starts at the critical value and goes left along the real axis. -/
def cut := {y : ℂ | y-criticalValue ∈ slitPlane}
def window := cut ∩ ball (0:ℂ) (1/5)

theorem cut_open : IsOpen cut :=
  isOpen_slitPlane.preimage (continuous_id.sub continuous_const)

theorem window_open : IsOpen window := cut_open.inter isOpen_ball

theorem zero_window : (0:ℂ) ∈ window := by
  constructor
  · rw [cut,mem_ofPred_eq,mem_slitPlane_iff]
    left
    norm_num [criticalValue]
  · exact mem_ball_self (by norm_num)

def cubic (y : ℂ) := root (y-criticalValue) + sourcePoint

theorem cubic_right (hy : y ∈ cut) : model (cubic y) = y := by
  rw [cubic,translate_model,(root_solves hy).2,sub_add_cancel]

theorem cubic_analytic : AnalyticOnNhd ℂ cubic cut := fun _ hy =>
  ((root_analytic _ hy).comp (f := fun z => z-criticalValue)
    (analyticAt_id.sub analyticAt_const)).add analyticAt_const

theorem cubic_small (hy : y ∈ cut) : ‖cubic y‖ ≤ 9/4 * ‖y‖ := by
  have hh : 2/3 ≤ ‖1+cubic y‖ := by
    have hr := re_le_norm (1+cubic y)
    rw [add_re,one_re,cubic,add_re,sourcePoint] at hr
    norm_num [cubic,sourcePoint] at hr ⊢
    linarith [(root_solves hy).1.1]
  have ht := congrArg norm (cubic_right hy)
  rw [model,norm_mul,norm_pow] at ht
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hh 2)
    (norm_nonneg (cubic y))]

theorem cubic_mem (hy : y ∈ window) : cubic y ∈ domainV :=
  half_disk (mem_ball_zero_iff.mpr (by linarith [cubic_small hy.1,mem_ball_zero_iff.mp hy.2]))

theorem cubic_zero : cubic 0 = 0 := by
  have h := cubic_small zero_window.1
  simpa using h

theorem cubic_end (hy : y ∈ cut) : ‖cubic y - sourcePoint‖^2 ≤ ‖y-criticalValue‖ := by
  rw [cubic,add_sub_cancel_right]
  exact root_small hy

end LeanLibrary.CriticalInverse
