module

public import LeanLibrary.ComplexDynamics.TransitAlignment.Result

/-! The reflection line of the transit and the central escape band. -/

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

/-- The reciprocal displacement of the second multiplier has a
removable singularity, with value exactly 2πi. -/
theorem cost_at_zero : cost 0 = kappa := by
  let f := dslope (dslope CuspMirror.flip 0) 0
  have hc : ContinuousAt f 0 := ((flip_analytic.dslope 0).dslope 0).continuousAt
  have hd := continuousAt_dslope_same.mpr turn_jet.2.2.differentiableAt
  have hh : ContinuousAt (fun a => f a * dslope turn 0 (CuspMirror.flip a + a)) 0 := by
    refine hc.mul (hd.comp_of_eq (flip_analytic.continuousAt.add continuousAt_id) ?_)
    simp [flip_zero]
  have hs : ∀ᶠ a : ℂ in 𝓝 0, 2-turn a ∈ slitPlane :=
    (continuousAt_const.sub turn_jet.2.2.continuousAt).eventually
      (isOpen_slitPlane.eventually_mem flip_slit)
  have he : f 0 * dslope turn 0 (CuspMirror.flip 0 + 0) = -(dslope turn 0 0)^2 := by
    apply tendsto_nhds_unique (hh.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    apply ((hd.pow 2).neg.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,hs.filter_mono nhdsWithin_le_nhds] with a ha hu
    change a ≠ 0 at ha
    have hu' : turn (CuspMirror.flip a) = 2-turn a := by
      rw [CuspMirror.flip,turn,mul_div_cancel₀ _ kappa_size.2.2,Complex.exp_log (slitPlane_ne_zero hu)]
    have h₁ := sub_smul_dslope CuspMirror.flip 0 a
    have h₂ := sub_smul_dslope (dslope CuspMirror.flip 0) 0 a
    rw [smul_eq_mul,sub_zero,flip_zero,sub_zero] at h₁
    rw [smul_eq_mul,sub_zero,dslope_same,flip_jet.deriv,sub_neg_eq_add] at h₂
    have h₃ : a^2*f a = CuspMirror.flip a + a := by
      unfold f
      linear_combination a * h₂ + h₁
    have h₄ : turn (CuspMirror.flip a + a) = (2-turn a)*turn a := by
      conv_rhs => lhs;rw [← hu']
      rw [turn,turn,turn,mul_add,Complex.exp_add]
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    simp only [Pi.neg_apply,Pi.pow_apply]
    rw [mul_neg,← mul_pow,turn_chord,← mul_assoc,h₃,turn_chord,h₄]
    ring
  rw [flip_zero,zero_add,dslope_same,turn_jet.2.2.deriv] at he
  rw [CuspMirror.cost,dslope_same (f := CuspMirror.flip),flip_jet.deriv]
  change f 0 / -1 = _
  apply mul_right_cancel₀ kappa_size.2.2
  linear_combination -he

end LeanLibrary.MirrorLine
