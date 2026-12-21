module

public import LeanLibrary.ComplexDynamics.HeightBarrier.Height

/-! HeightBarrier — Branches. -/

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

def high (w : ℂ) := threshold (1-w.re) ≤ w.im

theorem step_high (hw : w.re ≤ 1) (hx : (forward w).re ≤ 1) (hy : high w) :
    1 < ‖w-1‖ ∧ high (forward w) := by
  have he : normSq (w-1) = (1-w.re)^2+w.im^2 := by
    rw [normSq_apply,sub_re,sub_im,one_im,one_re];ring
  have hr : 1 - (forward w).re = (1-w.re)-1+(1-w.re)/normSq (w-1) := by
    rw [forward,add_re,add_re,one_re,inv_re,sub_re,one_re];ring
  have hi : (forward w).im = w.im-w.im/normSq (w-1) := by
    rw [forward,add_im,add_im,one_im,inv_im,sub_im,one_im];ring
  obtain ⟨hl,hu⟩ := invariant (sub_nonneg.mpr hw) he hy (by rw [← hr];linarith)
  rw [normSq_eq_norm_sq] at hl
  refine ⟨by nlinarith [norm_nonneg (w-1)],?_⟩
  rw [high,hr,hi]
  exact hu.le

theorem persists (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z = -8/27)
    (hy : 14/5 < z.im+Real.pi) (n : ℕ) : high (raw L (n+1) z) := by
  have hn : clock L 0 z ≠ 0 := by rw [hz];norm_num
  have ht := ((height hl z).eventually (lt_mem_nhds hy))
  obtain ⟨m,hm,hk⟩ := (((tendsto_add_atTop_nat 1).eventually ht).and
    (eventually_ge_atTop n)).exists
  have hh : high (raw L (m+1) z) :=
    ((threshold_range (sub_nonneg.mpr (center_left hl hz m))).2.trans hm).le
  clear hm
  induction m,hk using Nat.le_induction with
  | base => exact hh
  | succ m _ ih =>
    apply ih
    have hu := center_left hl hz m
    rw [(finite hl hn (m+1)).2.2] at hu ⊢
    exact (step_high (center_left hl hz (m+1)) hu hh).2

theorem first_branch (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z = -8/27)
    (hy : 14/5 < z.im+Real.pi) : raw L 1 z = 1+I := by
  have hn : clock L 0 z ≠ 0 := by rw [hz];norm_num
  obtain ⟨_,hv,he⟩ := finite hl hn 0
  have hh := persists hl hz hy 0
  have hi := (threshold_range (sub_nonneg.mpr (center_left hl hz 0))).1.trans_le hh
  have h₀ : raw L 0 z = 2 := by rw [raw,hz,reciprocal,quadratic_coeff];norm_num
  have hs : (raw L 1 z-(1+I))*(raw L 1 z-(1-I)) = 0 := by
    rw [h₀,forward] at he
    field_simp at he
    linear_combination -he - Complex.I_sq
  rcases mul_eq_zero.mp hs with hu|hu
  · exact sub_eq_zero.mp hu
  rw [sub_eq_zero.mp hu] at hi
  norm_num at hi

theorem prescribed (hl : (L : Filter ℕ) ≤ atTop) (hz : clock L 0 z = -8/27)
    (hy : 14/5 < z.im+Real.pi) (n : ℕ) :
    0 < (raw L (n+1) z).im ∧ 1 < ‖raw L (n+2) z-1‖ := by
  have hn : clock L 0 z ≠ 0 := by rw [hz];norm_num
  have hu := center_left hl hz n
  refine ⟨(threshold_range (sub_nonneg.mpr hu)).1.trans_le (persists hl hz hy n),?_⟩
  rw [(finite hl hn (n+1)).2.2] at hu
  exact (step_high (center_left hl hz (n+1)) hu (persists hl hz hy (n+1))).1

end LeanLibrary.HeightBarrier
