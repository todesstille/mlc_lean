module

public import LeanLibrary.ComplexDynamics.CuspMirror.Result

/-! Physical passage across the positive real cusp ray at cubic scale. -/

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

/-- Scaled physical divided difference, including on the diagonal. -/
def chord (N : ℕ) (u v : ℂ) : ℂ :=
  let a := angle N u
  let b := angle N v
  (N*a) * (N*b) * turn b * dslope turn 0 (a-b) *
    (-(N*a)*dslope turn 0 a - (N*b)*dslope turn 0 b) / 4

def slope₀ : ℂ := -(kappa^2)/2

theorem turn_chord (x : ℂ) : x * dslope turn 0 x = turn x - 1 := by
  simpa only [smul_eq_mul,sub_zero,turn_jet.2.1] using sub_smul_dslope turn 0 x

theorem angle_diff (hu : (N:ℂ)-u ≠ 0) (hv : (N:ℂ)-v ≠ 0) :
    angle N u - angle N v = angle N u * angle N v * (u-v) := by
  unfold angle;field_simp;ring

theorem factor (hu : (N:ℂ)-u ≠ 0) (hv : (N:ℂ)-v ≠ 0) :
    (N:ℂ)^3 * (OuterBridge.plane N u - OuterBridge.plane N v) = chord N u v * (u-v) := by
  let a := angle N u
  let b := angle N v
  have he : turn a - turn b = turn b * dslope turn 0 (a-b) * a * b * (u-v) := by
    have hh : turn b * turn (a-b) = turn a := by
      rw [turn,turn,turn,← Complex.exp_add,show kappa*b+kappa*(a-b) = kappa*a by ring]
    have hl : a-b = a*b*(u-v) := angle_diff hu hv
    calc
      _ = turn b * ((a-b)*dslope turn 0 (a-b)) := by rw [turn_chord,mul_sub,hh,mul_one]
      _ = _ := by conv_lhs => arg 2;arg 1;rw [hl]
                  ring
  have hd : 2 - turn a - turn b = -a * dslope turn 0 a - b * dslope turn 0 b := by
    rw [neg_mul,turn_chord,turn_chord];ring
  change (N:ℂ)^3 * (cardioidParam (turn a)-cardioidParam (turn b)) = _
  rw [show cardioidParam (turn a)-cardioidParam (turn b) =
      (turn a-turn b)*(2-turn a-turn b)/4 by unfold cardioidParam;ring,he,hd]
  unfold chord
  dsimp only
  unfold a b
  ring

end LeanLibrary.MeridianArc
