module

public import LeanLibrary.ComplexDynamics.OuterBridge.Result

/-! Reflect a bounded phase through the real cusp meridian. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CuspMirror

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot LeanLibrary.PhaseWindow
open LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def flip (a : ℂ) := Complex.log (2-turn a) / kappa

theorem flip_zero : flip 0 = 0 := by
  rw [flip,turn_jet.2.1,show (2:ℂ)-1=1 by norm_num,Complex.log_one,zero_div]

theorem flip_slit : 2-turn 0 ∈ slitPlane := by
  rw [turn_jet.2.1,show (2:ℂ)-1=1 by norm_num]
  exact one_mem_slitPlane

theorem flip_analytic : AnalyticAt ℂ flip 0 :=
  ((analyticAt_const.fun_sub (turn_jet.1 0 (mem_univ _))).clog flip_slit).div_const

theorem flip_jet : HasDerivAt flip (-1) 0 := by
  have hh := ((turn_jet.2.2.const_sub 2).clog flip_slit).div_const kappa
  rw [turn_jet.2.1,show (2:ℂ)-1=1 by norm_num,div_one,neg_div,div_self kappa_size.2.2] at hh
  exact hh

def cost (a : ℂ) := dslope (dslope flip 0) 0 a / dslope flip 0 a

theorem cost_analytic : AnalyticAt ℂ cost 0 :=
  ((flip_analytic.dslope 0).dslope 0).div (flip_analytic.dslope 0)
    (by rw [dslope_same,flip_jet.deriv];norm_num)

theorem flip_sum (ha : a ≠ 0) (hh : dslope flip 0 a ≠ 0) :
    flip a ≠ 0 ∧ a⁻¹ + (flip a)⁻¹ = cost a := by
  have h₁ := sub_smul_dslope flip 0 a
  have h₂ := sub_smul_dslope (dslope flip 0) 0 a
  rw [smul_eq_mul,sub_zero,flip_zero,sub_zero] at h₁
  rw [smul_eq_mul,sub_zero,dslope_same,flip_jet.deriv,sub_neg_eq_add] at h₂
  rw [← h₁]
  refine ⟨mul_ne_zero ha hh,?_⟩
  rw [cost]
  field_simp
  linear_combination -h₂

def reflected (a : ℂ) := -conj (flip a)

theorem reflected_zero : reflected 0 = 0 := by simp [reflected,flip_zero]

theorem reflected_cont : ContinuousAt reflected 0 :=
  flip_analytic.continuousAt.star.neg

theorem reflection :
    ∀ᶠ a : ℂ in 𝓝 0, param (reflected a) = conj (param a) ∧
      dslope flip 0 a ≠ 0 ∧ ‖cost a‖ < ‖cost 0‖ + 1 := by
  have hn := (flip_analytic.dslope 0).continuousAt.eventually
    (eventually_ne_nhds (show dslope flip 0 0 ≠ 0 by rw [dslope_same,flip_jet.deriv];norm_num))
  have hs := (continuousAt_const.sub turn_jet.2.2.continuousAt).eventually
    (isOpen_slitPlane.eventually_mem flip_slit)
  filter_upwards [hn,hs,cost_analytic.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one _))] with a ha hh hb
  refine ⟨?_,ha,hb⟩
  change 2-turn a ∈ slitPlane at hh
  have he : turn (reflected a) = conj (2-turn a) := by
    change turn (SectorReflection.angleMirror (flip a)) = _
    rw [← SectorReflection.mirror_rotation,flip,turn,mul_div_cancel₀ _ kappa_size.2.2,
      Complex.exp_log (slitPlane_ne_zero hh)]
  rw [param,he,param,cardioidParam,cardioidParam]
  simp only [map_sub,map_pow,map_div₀,map_ofNat]
  ring

end LeanLibrary.CuspMirror
