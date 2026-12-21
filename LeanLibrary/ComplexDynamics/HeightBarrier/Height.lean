module

public import LeanLibrary.ComplexDynamics.HeightBarrier.Invariant

/-! HeightBarrier — Height. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HeightBarrier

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

theorem reflection (hl : (L : Filter ℕ) ≤ atTop) (n : ℕ) (z : ℂ) :
    raw L n (mirror z) = conj (raw L n z) := by
  have he : mirror z - (n:ℂ) = mirror (z-n) := by
    simp only [mirror,map_add,map_sub,map_natCast];ring
  rw [raw,raw,same_profile hl (mirror z) n,same_profile hl z n,he,MirrorLine.symmetry hl,
    reciprocal,reciprocal,quadratic_coeff]
  simp only [map_neg,map_inv₀,map_mul,map_div₀,map_ofNat]

theorem height (hl : (L : Filter ℕ) ≤ atTop) (z : ℂ) :
    Tendsto (fun n => (raw L n z).im) atTop (𝓝 (z.im+Real.pi)) := by
  have hh := Complex.continuous_im.continuousAt.tendsto.comp (difference hl z (mirror z))
  have he : (z - mirror z).im/2 = z.im+Real.pi := by simp [mirror,kappa];ring
  rw [← he]
  apply (hh.div_const 2).congr
  intro n
  simp only [Function.comp_apply,reflection hl,sub_im,conj_im]
  ring

theorem finite (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z ≠ 0) (n : ℕ) :
    clock L n z ≠ 0 ∧ raw L (n+1) z-1 ≠ 0 ∧
      raw L n z = forward (raw L (n+1) z) := by
  have hf (k : ℕ) : clock L k z ≠ 0 := by
    induction k with
    | zero => exact hz
    | succ k ih =>
      intro he
      apply ih
      rw [clock_step hl,he]
      simp [Qzero]
  have hu : raw L (n+1) z - 1 ≠ 0 := by
    intro he
    rw [raw,reciprocal,quadratic_coeff] at he
    have hh := hf (n+1)
    field_simp at he
    apply hf n
    rw [clock_step hl,Qzero]
    linear_combination -clock L (n+1) z/16 * he
  refine ⟨hf n,hu,?_⟩
  rw [raw,clock_step hl]
  exact transform (hf _) hu

theorem left_of_pole (hh : (forward w).re ≤ 2) : w.re ≤ 1 := by
  by_contra! h
  have hx : 0 ≤ (w-1).re/normSq (w-1) :=
    div_nonneg (by rw [sub_re,one_re];linarith) (normSq_nonneg _)
  rw [forward,add_re,add_re,one_re,inv_re] at hh
  linarith

theorem center_left (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z = -8/27)
    (n : ℕ) : (raw L (n+1) z).re ≤ 1 := by
  have hn : clock L 0 z ≠ 0 := by rw [hz];norm_num
  have he (k : ℕ) := (finite hl hn k).2.2
  induction n with
  | zero =>
    apply left_of_pole
    rw [← he,raw,hz,reciprocal,quadratic_coeff]
    norm_num
  | succ n ih =>
    apply left_of_pole
    rw [← he]
    linarith

end LeanLibrary.HeightBarrier
