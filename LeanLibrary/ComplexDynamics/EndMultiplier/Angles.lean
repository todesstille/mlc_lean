module

public import LeanLibrary.ComplexDynamics.EndMultiplier.Limits

public import LeanLibrary.ComplexDynamics.ParabolicReturn.Result

/-! Exact signed multipliers before and after the normalization of the model. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.EndMultiplier

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

theorem shifted (s t : ℂ) (j : ℕ) :
    level s j 1 + t = 1+t+s*(j:ℂ)*I := by
  simp only [level,ofReal_one,ofReal_natCast]
  ring

theorem upper (L : Tail h a D W N n t 1 Q) (A : Atlas 1 Q) (ha : 0 < a.re)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (B : Band t r N n) :
    multiplier 1 Q = turn a⁻¹ := by
  have hw : 1 + t ∈ wide N := by
    simpa [level] using (B.inside (H := 0) A.sign (by norm_num : (1:ℝ) ∈ Set.Icc 1 2))
  have hl := upper_limit p hn win (U := fun _ => 1+t) tendsto_const_nhds hw
    (by simp;linarith [B.depth]) (d := fun j => (1:ℂ)*j*I) (by simp)
    (by simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha)
  have he := L.derivative A (L.positive p hn win B A.sign)
    (b := a⁻¹) (by simpa only [shifted] using hl)
  simpa only [one_mul] using he

theorem lower (L : Tail h a D W N n t (-1) Q) (A : Atlas (-1) Q) (ha : 0 < a.re)
    (p : Passage h a D R ρ W) (hn : (N:ℝ)+reserve R D ≤ a⁻¹.re)
    (win : HighTransit.Window a D r N n) (B : Band t r N n) :
    multiplier (-1) Q = turn (beta h a)⁻¹ := by
  have hw : 1 + t ∈ wide N := by
    simpa [level] using (B.inside (H := 0) A.sign (by norm_num : (1:ℝ) ∈ Set.Icc 1 2))
  have hl := lower_limit p hn win (U := fun _ => 1+t) tendsto_const_nhds hw
    (by simp;linarith [B.depth]) (d := fun j => (-1:ℂ)*j*I) (by simp)
    (by simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha))
  have he := L.derivative A (L.positive p hn win B A.sign)
    (b := -(beta h a)⁻¹) (by simpa only [shifted] using hl)
  simpa only [neg_one_mul,neg_neg] using he

end LeanLibrary.EndMultiplier
