module

public import LeanLibrary.ComplexDynamics.LeftRay.Result

/-! A compact window around the full scaled dyadic approach. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.RayWindow

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

open LeanLibrary.CuspMirror LeanLibrary.MeridianArc LeanLibrary.TransitAlignment
open LeanLibrary.OrbitComparison LeanLibrary.HyperbolicComponents
open LeanLibrary.ExteriorLogarithm LeanLibrary.InouShishikura LeanLibrary.Tuning
open scoped ComplexConjugate

variable {L : Ultrafilter ℕ} {U : ℕ → ℂ}
open LeanLibrary.LiftedFamily

open LeanLibrary.RotationTree LeanLibrary.RationalAttachments LeanLibrary.SatelliteTower
open LeanLibrary.InnerMultiplier LeanLibrary.CardioidPortrait LeanLibrary.MirrorLine
open LeanLibrary.BlockFraction LeanLibrary.BoundaryExtension
variable {g : ℂ → ℂ} {B C : ℝ} {D : Set ℂ}
open LeanLibrary.RationalSatelliteChains

open LeanLibrary.MarkedCenter LeanLibrary.RotationSheets LeanLibrary.ReturnRecognition
open LeanLibrary.SatelliteTangency
variable {F H : ℂ → ℂ} {θ : ℚ} {p q : ℕ}

open LeanLibrary.CenterContact
variable {d D₀ Y : ℝ}

open LeanLibrary.HeightBarrier LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge
open LeanLibrary.SheetEscape LeanLibrary.TransitArcs LeanLibrary.PhaseWindow
open LeanLibrary.PhaseTargets

open LeanLibrary.CenterHistory
variable {P : ℂ → ℂ} {V : Set ℂ}

open LeanLibrary.TrappedReturn LeanLibrary.OuterBridge LeanLibrary.CenterRadius
variable {K : Set ℂ}

open LeanLibrary.CompanionTip LeanLibrary.ArmExterior LeanLibrary.CanonicalRays
open LeanLibrary.CanonicalFixedMarks LeanLibrary.RayPersistence LeanLibrary.ZeroRayLanding
open LeanLibrary.DynamicalRays

open LeanLibrary.Tuning.CriticalRay LeanLibrary.ClosedRay LeanLibrary.ExternalEscape
open LeanLibrary.MovingRayTurn LeanLibrary.ParameterRays LeanLibrary.ChildRayPortrait

open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalPotential
open LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants LeanLibrary.HighContraction LeanLibrary.HighSeriesLimit
open LeanLibrary.ExteriorStability LeanLibrary.ScaledIteration LeanLibrary.HighInjectivity
open LeanLibrary.RayQuadrant LeanLibrary.HighRayLevels
variable {c : ℂ} {H₀ : ℕ → ℂ → ℂ} {σ : ℝ}

open LeanLibrary.LeftRay LeanLibrary.SignedTip

/-- The window allows both signs of the square root. -/
def core := {z : ℂ | ‖z‖ ≤ 7 ∧ (z^2).re ≤ -(1/5)}

def edge := {z : ℂ | ‖z‖ ≤ 8 ∧ 2 ≤ ‖z‖^2 ∧ 1/4 ≤ |z.im|}

def window := (core ∪ edge) ∪ targets

theorem compact_window : IsCompact window := by
  have hh : IsCompact core := by
    change IsCompact ({z : ℂ | ‖z‖ ≤ 7} ∩ {z : ℂ | (z^2).re ≤ -(1/5)})
    rw [show {z : ℂ | ‖z‖ ≤ 7} = closedBall (0:ℂ) 7 by ext; simp]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le (by fun_prop) continuous_const)
  have he : IsCompact edge := by
    change IsCompact ({z : ℂ | ‖z‖ ≤ 8} ∩ ({z : ℂ | 2 ≤ ‖z‖^2} ∩ {z : ℂ | 1/4 ≤ |z.im|}))
    rw [show {z : ℂ | ‖z‖ ≤ 8} = closedBall (0:ℂ) 8 by ext; simp]
    exact (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const (by fun_prop)).inter (isClosed_le continuous_const (by fun_prop)))
  exact (hh.union he).union OuterBridge.compact

theorem core_height (hz : z ∈ core) : 1/4 ≤ |z.im| ∧ 1/5 ≤ ‖z‖^2 := by
  have hh := hz.2
  rw [sq,mul_re] at hh
  constructor
  · by_contra! h
    obtain ⟨hl,hu⟩ := abs_lt.mp h
    nlinarith [sq_nonneg z.re]
  · nlinarith [Complex.sq_norm_sub_sq_re z,sq_nonneg z.re]

theorem window_mem : window ⊆ X := by
  have he {z : ℂ} (ha : ‖z‖ ≤ 8) (hb : 1/5 ≤ ‖z‖^2) (hc : 1/4 ≤ |z.im|) : z ∈ X := by
    have hi : z.im ≠ 0 := abs_pos.mp (by linarith)
    have hh : 1/20 < ‖project z‖ ∧ ‖project z‖ < 27 := by
      have hp : 0 < ‖z‖^2 := by linarith
      rw [project_norm,lt_div_iff₀ hp,div_lt_iff₀ hp]
      constructor <;> nlinarith [norm_nonneg z]
    refine ⟨by rintro rfl;exact hi rfl,hh.1,?_,Or.inr ⟨hi,by linarith⟩⟩
    exact ((re_le_norm _).trans_lt hh.2).trans_le (le_add_of_nonneg_right (by positivity))
  rintro z ((h|h)|h)
  · exact he (h.1.trans (by norm_num)) (core_height h).2 (core_height h).1
  · exact he h.1 (le_trans (by norm_num) h.2.1) h.2.2
  · exact targets_mem h

def image (a u : ℂ) := turn a * (27/16*u^2+1/2)

theorem image_eq (hp : Sheet n B K P) (hu : u ∈ K) :
    (quadraticMap (OuterBridge.plane n (P u)))^[n+1] 0 = image (angle n (P u)) u :=
  affine_hit (hp.hits _ hu)

end LeanLibrary.RayWindow
