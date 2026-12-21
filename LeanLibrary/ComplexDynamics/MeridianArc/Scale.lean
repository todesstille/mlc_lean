module

public import LeanLibrary.ComplexDynamics.MeridianArc.Limit

/-! MeridianArc — Scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MeridianArc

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
open LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

theorem scale (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℂ, ‖u‖ ≤ B → ‖v‖ ≤ B →
      3 * dist u v ≤ (N:ℝ)^3 * dist (OuterBridge.plane N u) (OuterBridge.plane N v) ∧
      (N:ℝ)^3 * dist (OuterBridge.plane N u) (OuterBridge.plane N v) ≤ 42 * dist u v := by
  filter_upwards [uniform_chord B one_pos,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop B)] with N h hN
  intro u v hu hv
  have hn (t : ℂ) (ht : ‖t‖ ≤ B) : (N:ℂ)-t ≠ 0 :=
    sub_ne_zero.mpr (fun e => by rw [← e,Complex.norm_natCast] at ht;linarith)
  have he := congrArg norm (factor (hn u hu) (hn v hv))
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul] at he
  have hs : ‖slope₀‖ = ‖kappa‖^2 / 2 := by rw [slope₀,norm_div,norm_neg,norm_pow,norm_ofNat]
  have hl := h u v hu hv
  have hh : 3 ≤ ‖chord N u v‖ ∧ ‖chord N u v‖ ≤ 42 := by
    constructor <;> nlinarith [kappa_size.1,kappa_size.2.1,norm_sub_norm_le (chord N u v) slope₀,
      norm_sub_norm_le slope₀ (chord N u v),norm_sub_rev (chord N u v) slope₀]
  rw [dist_eq_norm,dist_eq_norm,he]
  exact ⟨mul_le_mul_of_nonneg_right hh.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right hh.2 (norm_nonneg _)⟩

theorem meridian (ha : 0 < (turn a).im) (he : (param a).im = 0) : 1/4 < (param a).re := by
  have hh : (turn a).im * (1-(turn a).re) = 0 := by
    simp [param,cardioidParam,pow_two,div_eq_mul_inv,mul_im] at he
    linarith
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ha.ne')
  simp [param,cardioidParam,pow_two,div_eq_mul_inv,mul_re,← hr]
  nlinarith

end LeanLibrary.MeridianArc
