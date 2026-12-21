module

public import LeanLibrary.ComplexDynamics.CriticalShot.Wedge

/-! CriticalShot — Projection. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalShot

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


open LeanLibrary.MovingPhase
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {α V : ℕ → ℂ} {g : ℕ → ℂ → ℂ}

theorem untwisted (ha : Tendsto α atTop (𝓝 0))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0) : Moves g f 0 := by
  have hh : Moves (fun n y => (turn (α n))⁻¹ * y) id 0 :=
    ((BaseLimit.unturn ha).mul (stationary analyticAt_id)).source
      (Eventually.of_forall fun _ => (one_mul _).symm)
  apply (hm.comp hh).replace
  filter_upwards with p
  simp only [comp_apply,twist,mul_inv_cancel_left₀ (by exact Complex.exp_ne_zero _ :
    turn (α p.1) ≠ 0)]

def reciprocal (f : ℂ → ℂ) (z : ℂ) := -(coeff f * z)⁻¹

/-- This identity also holds at poles with Lean's convention for division. -/
theorem reciprocal_tau (hi : Input h a) (v : ℂ) :
    reciprocal h (tau a (fixedPt h a) v) =
      dslope Complex.exp 0 (-kappa*a*v) * (-kappa) * v / (coeff h * (fixedPt h a/a)) := by
  have he := sub_smul_dslope Complex.exp 0 (-kappa*a*v)
  rw [smul_eq_mul,sub_zero,Complex.exp_zero] at he
  rw [reciprocal,tau,CylinderProjection.factor,mul_div_assoc',inv_div,
    ← neg_div,neg_sub,← he]
  field_simp [CompactReentry.distinct hi,hi.nonzero,coeff_ne hi.base]

theorem limit_projection (hf : f ∈ baseClass) (ha : Tendsto α atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, Input (g n) (α n))
    (hm : Moves (fun n => twist (g n) (turn (α n))) f 0)
    (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => reciprocal (g n) (tau (α n) (fixedPt (g n) (α n)) (V n))) atTop
      (𝓝 v) := by
  have hc : Tendsto (fun n => coeff (g n)) atTop (𝓝 (coeff f)) :=
    (untwisted ha hm).divided.derivative.limit.eval tendsto_id tendsto_const_nhds
  have hb := hc.mul (CompactReentry.ratio_limit hf ha hi hm)
  rw [mul_div_cancel₀ _ (coeff_ne hf)] at hb
  have hw := (ha.const_mul (-kappa)).mul hv
  rw [mul_zero,zero_mul] at hw
  have hd := (continuousAt_dslope_same.mpr
    (Complex.hasDerivAt_exp 0).differentiableAt).tendsto.comp hw
  rw [dslope_same,(Complex.hasDerivAt_exp 0).deriv,Complex.exp_zero] at hd
  have hk := neg_ne_zero.mpr kappa_size.2.2
  have hs := ((hd.mul_const (-kappa)).mul hv).div hb hk
  rw [one_mul,mul_div_cancel_left₀ _ hk] at hs
  exact hs.congr' (hi.mono fun n hn => (reciprocal_tau hn (V n)).symm)

end LeanLibrary.CriticalShot
