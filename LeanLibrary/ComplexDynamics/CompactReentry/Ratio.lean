module

public import LeanLibrary.ComplexDynamics.MovingDiagram.Result

/-! The unscaled logarithmic sheet converges to the physical parabolic clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CompactReentry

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

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {f : ℂ → ℂ} {g : ℕ → ℂ → ℂ} {α : ℕ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q : Label → ℂ → ℂ}

theorem distinct (p : Input h a) : fixedPt h a ≠ 0 := by
  intro he
  have ht := p.lower
  rw [he,norm_zero] at ht
  linarith [norm_pos_iff.mpr p.nonzero]

theorem fixed_identity (p : Input h a) :
    fixedPt h a * dslope (slopeMap (twist h (turn a))) 0 (fixedPt h a) = 1 - turn a := by
  have he := sub_smul_dslope (slopeMap (twist h (turn a))) 0 (fixedPt h a)
  rw [sub_zero,smul_eq_mul] at he
  rw [he,slopeMap,dslope_of_ne _ (distinct p),slope_def_field,sub_zero,
    second_fixed p,(origin_fixed p.base _).1,sub_zero,div_self (distinct p),dslope_same,
    (origin_fixed p.base _).2]

theorem sigma_limit (ha : Tendsto α atTop (𝓝 0)) (hi : ∀ᶠ n in atTop, Input (g n) (α n)) :
    Tendsto (fun n => fixedPt (g n) (α n)) atTop (𝓝 0) := by
  have h := ha.norm.const_mul (60:ℝ)
  rw [norm_zero,mul_zero] at h
  exact squeeze_zero_norm' (hi.mono fun _ hn => hn.upper) h

theorem ratio_limit (hf : f ∈ baseClass) (ha : Tendsto α atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, Input (g n) (α n))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0) :
    Tendsto (fun n => fixedPt (g n) (α n)/α n) atTop (𝓝 (-kappa / coeff f)) := by
  let C (n : ℕ) := dslope (slopeMap (twist (g n) (turn (α n)))) 0 (fixedPt (g n) (α n))
  have hc : Tendsto C atTop (𝓝 (coeff f)) := by
    have H := hm.divided.divided.limit.eval tendsto_id (sigma_limit ha hi)
    rw [dslope_same] at H
    exact H
  have ht := (continuousAt_dslope_same.mpr turn_jet.2.2.differentiableAt).tendsto.comp ha
  rw [dslope_same,turn_jet.2.2.deriv] at ht
  refine (ht.neg.div hc (coeff_ne hf)).congr' ?_
  filter_upwards [hi,hc.eventually (eventually_ne_nhds (coeff_ne hf))] with n hn hne
  change -dslope turn 0 (α n) / C n = fixedPt (g n) (α n) / α n
  rw [div_eq_div_iff hne hn.nonzero,neg_mul,mul_comm (dslope _ _ _)]
  have he := sub_smul_dslope turn 0 (α n)
  rw [smul_eq_mul,sub_zero,turn_jet.2.1] at he
  rw [he,neg_sub]
  exact (fixed_identity hn).symm

end LeanLibrary.CompactReentry
