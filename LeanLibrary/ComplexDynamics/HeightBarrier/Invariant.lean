module

public import LeanLibrary.ComplexDynamics.HeightBarrier.Certificates

/-! HeightBarrier — Invariant. -/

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

theorem compare_radius (hd : 1/2 ≤ d) (hr : radiusSq d ≤ R) :
    (d+1/5)*(d+2/5+d/R) < (6/5)*(R-d) := by
  have hp : 0 < d := by linarith
  have hs : 0 < radiusSq d := by unfold radiusSq;positivity
  have hh : (d+1/5)*(d+2/5+d/radiusSq d) < (6/5)*(radiusSq d-d) := by
    apply lt_of_mul_lt_mul_right _ hs.le
    rw [mul_assoc,add_mul (d+2/5),div_mul_cancel₀ _ hs.ne',mul_right_comm (6/5:ℝ)]
    exact large_certificate hd
  refine lt_of_le_of_lt ?_ (hh.trans_le ?_)
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_left hp.le hs hr)) (by linarith)
  · linarith

theorem pole_excluded (hd : 0 ≤ d) (hr : R = d^2+Y^2)
    (hy : threshold d ≤ Y) (hp : 0 ≤ d-1+d/R) :
    1/2 ≤ d ∧ 1 < R := by
  have hh := (threshold_range hd).1
  have hl : radiusSq d ≤ R := by unfold radiusSq;nlinarith
  have hn : 0 < R := by nlinarith
  have hf : 1/2 ≤ d := by
    by_contra! h
    have hu := small_certificate hd h.le
    have he := (le_div_iff₀ hn).mp (show 1-d ≤ d/R by linarith)
    nlinarith
  exact ⟨hf,by nlinarith [at_half hf]⟩

/-- If the image remains to the left of the pole, the high region
maps into itself with strict room and no change of inverse sheet. -/
theorem invariant (hd : 0 ≤ d) (hr : R = d^2+Y^2)
    (hy : threshold d ≤ Y) (hp : 0 ≤ d-1+d/R) :
    1 < R ∧ threshold (d-1+d/R) < Y-Y/R := by
  obtain ⟨hl,hu⟩ := pole_excluded hd hr hy hp
  have ht := (threshold_range hd).1
  have hm := compare_radius hl (show radiusSq d ≤ R by unfold radiusSq;nlinarith)
  have hn : 0 < R := by linarith
  refine ⟨hu,lt_of_lt_of_le (b := threshold d*(1-1/R)) ?_ ?_⟩
  · have hs : 0 < 5*(d-1+d/R)+7 := by linarith
    have he : (threshold d * (1-1/R) - threshold (d-1+d/R)) *
        (5*(5*d+7)*(5*(d-1+d/R)+7)*R) =
        350*((6/5)*(R-d)-(d+1/5)*(d+2/5+d/R)) := by
      have hh : 0 < 5*d+7 := by positivity
      have haux (v : ℝ) (hv : 0 < 5*v+7) :
          (threshold d * (1-1/R) - threshold v) * (5*(5*d+7)*(5*v+7)*R) =
          14*((5*d+1)*(R-1)*(5*v+7)-(5*v+1)*(5*d+7)*R) := by
        unfold threshold
        field_simp
      rw [haux _ hs]
      field_simp
      ring
    apply sub_pos.mp
    apply pos_of_mul_pos_left _ (show 0 ≤ 5*(5*d+7)*(5*(d-1+d/R)+7)*R by positivity)
    rw [he];linarith
  · rw [show Y-Y/R = Y*(1-1/R) by ring]
    exact mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (div_le_one_of_le₀ hu.le hn.le))

end LeanLibrary.HeightBarrier
