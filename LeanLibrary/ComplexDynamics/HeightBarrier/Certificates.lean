module

public import LeanLibrary.ComplexDynamics.CenterContact.Result

/-! An invariant lower barrier on the imaginary part of reciprocal histories. -/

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

/-- Height in terms of horizontal distance from the pole 1. -/
def threshold (d : ℝ) : ℝ := 14*(5*d+1)/(5*(5*d+7))

def radiusSq (d : ℝ) : ℝ := d^2+(threshold d)^2

theorem threshold_range (hd : 0 ≤ d) : 0 < threshold d ∧ threshold d < 14/5 := by
  unfold threshold
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (by positivity)]
  linarith

theorem at_half (hd : 1/2 ≤ d) : 1 < threshold d := by
  rw [threshold,lt_div_iff₀ (by linarith)]
  linarith

theorem large_certificate (hd : 1/2 ≤ d) :
    (d+1/5)*((d+2/5)*radiusSq d+d) <
    (6/5)*radiusSq d*(radiusSq d-d) := by
  let t := d-1/2
  have ht : 0 ≤ t := sub_nonneg.mpr hd
  have he : (3125*(5*d+7)^4) *
      ((6/5)*radiusSq d*(radiusSq d-d) - (d+1/5)*((d+2/5)*radiusSq d+d)) =
      390625*t^8 + 234375*t^7 + 4640625*t^6/2 + 971875*t^5/4 + 194648125*t^4/4 +
      1695639125*t^3/16 + 2541781575*t^2/32 + 1567187905*t/64 + 690659771/256 := by
    have hh : 0 < 5*d+7 := by linarith
    unfold radiusSq threshold t
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 3125*(5*d+7)^4 by positivity)
  rw [he]
  positivity

theorem small_certificate (hd : 0 ≤ d) (hu : d ≤ 1/2) :
    d < (1-d)*radiusSq d := by
  have he : (25*(5*d+7)^2) * ((1-d)*radiusSq d-d) =
      -625*d^5 - 1125*d^4 - 5000*d^3 + 2415*d^2 + 539*d +196 := by
    have hh : 0 < 5*d+7 := by linarith
    unfold radiusSq threshold
    field_simp
    ring
  apply sub_pos.mp
  apply pos_of_mul_pos_right _ (show (0:ℝ) ≤ 25*(5*d+7)^2 by positivity)
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg d),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hd 3),
    mul_le_mul_of_nonneg_right hu (pow_nonneg hd 4)]

end LeanLibrary.HeightBarrier
