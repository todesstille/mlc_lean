module

public import LeanLibrary.ComplexDynamics.HeightBarrier.Result

/-! Reading the inverse sheet of the actual primary satellite center. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CenterHistory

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

theorem sign_root (hu : u ∈ X) (hi : 0 < u.im) :
    0 < (stepQ u ^ 2).im := by
  let v := Complex.sqrt (RepellingWedge.factor u)
  have hv : 0 < v.re := (Complex.sqrt_re_pos_iff _).mpr (factor_slit hu)
  have hh : 0 < (signedRoot u).im := by
    by_contra! h
    have hu' := h
    rw [signedRoot,mul_im] at hu'
    have h₀ : u.re * v.im < 0 := by linarith [mul_pos hi hv]
    have hn : u.re ≠ 0 := left_ne_zero_of_mul (ne_of_lt h₀)
    have h₁ : 0 < u.re * (signedRoot u).re := by
      rw [signedRoot,mul_re]
      change 0 < u.re * (u.re*v.re-u.im*v.im)
      nlinarith [mul_pos (sq_pos_of_ne_zero hn) hv,mul_neg_of_pos_of_neg hi h₀]
    have he := congrArg Complex.im (signedRoot_sq hu)
    norm_num [sq,mul_im] at he
    have hm := congrArg (u.re * ·) he
    linarith [mul_nonpos_of_nonneg_of_nonpos h₁.le h,mul_pos (sq_pos_of_ne_zero hn) hi]
  rw [stepQ,Complex.sq_sqrt,preQ]
  norm_num [mul_im]
  linarith

theorem positive_sheet (hu : u ∈ X) (hi : 0 < u.im) (n : ℕ) :
    0 < (stepQ^[n] u).im := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    rw [iterate_succ_apply']
    have hv := stepQ_maps.iterate n hu
    have hh := sign_root hv ih
    rw [sq,mul_im] at hh
    apply pos_of_mul_pos_right _ (stepQ_pos hv).le
    linarith

theorem one_inverse (hx : 0 < x.im) (hy : 0 < y.im) (he : Qzero x = Qzero y) :
    x = y := by
  have hh : (x-y)*(16+27*(x+y)) = 0 := by
    unfold Qzero at he
    linear_combination 16*he
  rcases mul_eq_zero.mp hh with h|h
  · exact sub_eq_zero.mp h
  have hu := congrArg Complex.im h
  norm_num [mul_im] at hu
  linarith

theorem positive_clock (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z = -8/27)
    (hy : 14/5 < z.im+Real.pi) (n : ℕ) : 0 < (clock L (n+1) z).im := by
  have hh := (prescribed hl hz hy n).1
  rw [raw,reciprocal,quadratic_coeff,neg_im,inv_im,neg_div,neg_neg] at hh
  have hu : 0 < (27/16 * clock L (n+1) z : ℂ).im := by
    by_contra! h
    exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg h (normSq_nonneg _)) hh
  norm_num [mul_im] at hu
  linarith

theorem history (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z = -8/27)
    (hy : 14/5 < z.im+Real.pi) (n : ℕ) :
    clock L n z = (stepQ^[n] (axis centerMark))^2 := by
  have hu := axis_mem TransitArcs.marked.1
  have hi : 0 < (axis centerMark).im := by
    simp [axis,centerMark]
  induction n with
  | zero => rw [hz,iterate_zero_apply,marks_sq.1]
  | succ n ih =>
    rw [iterate_succ_apply']
    have hv := stepQ_maps.iterate n hu
    apply one_inverse (positive_clock hl hz hy n) (sign_root hv (positive_sheet hu hi n))
    rw [stepQ_projects hv,← clock_step hl,ih]

end LeanLibrary.CenterHistory
