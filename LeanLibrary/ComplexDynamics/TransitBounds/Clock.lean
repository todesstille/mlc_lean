module

public import LeanLibrary.ComplexDynamics.TransitBounds.Profile

/-! TransitBounds — Clock. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitBounds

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
open LeanLibrary.MeridianArc LeanLibrary.CuspMirror LeanLibrary.OuterBridge LeanLibrary.PhaseTargets LeanLibrary.TransitArcs
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

variable {F : ℂ → ℂ → ℂ} {P : ℂ → ℂ} {B : ℝ}

def clock (L : Ultrafilter ℕ) (n : ℕ) (x : ℂ) :=
  profile L (fun k => k-n) (x-n)

variable {L : Ultrafilter ℕ}

theorem late {n : ℕ} (h : (L : Filter ℕ) ≤ atTop) :
    Tendsto (fun k => k-n) (L : Filter ℕ) atTop := by
  apply Tendsto.mono_left _ h
  exact tendsto_atTop.2 (fun a => (eventually_ge_atTop (n+a)).mono fun _ h' => by omega)

theorem clock_entire (h : (L : Filter ℕ) ≤ atTop) (n : ℕ) :
    Differentiable ℂ (clock L n) :=
  (profile_entire (late h)).comp (differentiable_id.sub_const _)

theorem step (hu : n+1 ≤ N) (t : ℂ) :
    picture (N-n) (t-n) = turn (angle N t) *
      Qzero (picture (N-(n+1)) (t-↑(n+1:ℕ))) := by
  rw [picture,picture,← change_time (show N = n+(N-n) by omega),
    ← change_time (show N = n+1+(N-(n+1)) by omega),show N-n = N-(n+1)+1 by omega,
    orbit_step]

theorem angle_zero (x : ℂ) : Tendsto (fun N => angle N x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro r hr
  filter_upwards [angle_small ‖x‖ hr] with N hn
    using (hn x (mem_closedBall_zero_iff.mpr le_rfl)).1

theorem clock_step (h : (L : Filter ℕ) ≤ atTop) (t : ℂ) (n : ℕ) :
    clock L n t = Qzero (clock L (n+1) t) := by
  have hc : Continuous Qzero := by unfold Qzero;fun_prop
  have hh := turn_jet.2.2.continuousAt.tendsto.comp ((angle_zero t).mono_left h)
  rw [turn_jet.2.1] at hh
  have hv := hh.mul (hc.continuousAt.tendsto.comp
    (profile_limit (late (n := n+1) h) (t-↑(n+1:ℕ))))
  rw [one_mul] at hv
  apply tendsto_nhds_unique (profile_limit (late (n := n) h) (t-n))
  exact hv.congr' ((eventually_ge_atTop (n+1)).filter_mono h |>.mono fun _ hn => (step hn t).symm)

end LeanLibrary.TransitBounds
