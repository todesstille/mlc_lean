module

public import LeanLibrary.ComplexDynamics.MeridianArc.Chord

/-! MeridianArc — Limit. -/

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

variable {d : ℕ → ℕ} {U V : ℕ → ℂ}

theorem scaled_angle (hd : Tendsto d atTop atTop) (hu : ∀ i, ‖U i‖ ≤ B) :
    Tendsto (fun i => angle (d i) (U i)) atTop (𝓝 0) ∧
    Tendsto (fun i => (d i:ℂ)*angle (d i) (U i)) atTop (𝓝 1) := by
  have ha : Tendsto (fun i => angle (d i) (U i)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro r hr
    filter_upwards [hd.eventually (angle_small B hr)] with i hi
      using (hi (U i) (mem_closedBall_zero_iff.mpr (hu i))).1
  refine ⟨ha,?_⟩
  have hz : Tendsto (fun i => U i*angle (d i) (U i)) atTop (𝓝 0) := by
    have hh := ha.norm.const_mul B
    rw [norm_zero,mul_zero] at hh
    exact squeeze_zero_norm (fun i => by
      rw [norm_mul];exact mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _)) hh
  have hs := hz.const_add 1
  rw [add_zero] at hs
  apply hs.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop.comp hd).eventually
    (eventually_gt_atTop B)] with i hi
  have hn : (d i:ℂ)-U i ≠ 0 := by
    apply norm_pos_iff.mp
    apply lt_of_lt_of_le _ (re_le_norm _)
    rw [sub_re,natCast_re]
    exact sub_pos.mpr ((re_le_norm (U i)).trans (hu i) |>.trans_lt hi)
  change 1 + U i*angle (d i) (U i) = _
  unfold angle;field_simp;ring

theorem limit_chord (hd : Tendsto d atTop atTop)
    (hu : ∀ i, ‖U i‖ ≤ B) (hv : ∀ i, ‖V i‖ ≤ B) :
    Tendsto (fun i => chord (d i) (U i) (V i)) atTop (𝓝 slope₀) := by
  obtain ⟨ha,ha'⟩ := scaled_angle hd hu
  obtain ⟨hb,hb'⟩ := scaled_angle hd hv
  have hl := (continuousAt_dslope_same.mpr turn_jet.2.2.differentiableAt).tendsto
  rw [dslope_same,turn_jet.2.2.deriv] at hl
  have ht := turn_jet.2.2.continuousAt.tendsto.comp hb
  rw [turn_jet.2.1] at ht
  have hm := ha.sub hb
  rw [sub_zero] at hm
  have hh := ((((ha'.mul hb').mul ht).mul (hl.comp hm)).mul
    ((ha'.neg.mul (hl.comp ha)).sub (hb'.mul (hl.comp hb)))).div_const 4
  convert hh using 2
  · rfl
  · unfold slope₀;ring

theorem uniform_chord (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u v : ℂ, ‖u‖ ≤ B → ‖v‖ ≤ B →
      ‖chord N u v - slope₀‖ < ε := by
  by_contra hn
  obtain ⟨d,hd,hh⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hh
  choose U V hu hv he using hh
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp (limit_chord hd.tendsto_atTop hu hv) ε hε).exists
  rw [dist_eq_norm] at hi
  exact not_lt.mpr (he i) hi

end LeanLibrary.MeridianArc
