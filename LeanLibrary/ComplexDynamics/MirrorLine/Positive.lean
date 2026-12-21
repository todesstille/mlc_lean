module

public import LeanLibrary.ComplexDynamics.MirrorLine.Symmetry

/-! MirrorLine — Positive. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MirrorLine

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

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

theorem mirror_fixed (hz : z.im = -Real.pi) : mirror z = z := by
  apply Complex.ext <;> simp [mirror,kappa,hz];ring

theorem symmetry_offset (hl : (L : Filter ℕ) ≤ atTop) (hz : z.im = -Real.pi) (n : ℕ) :
    (clock L n z).im = 0 := by
  rw [same_profile hl,← Complex.conj_eq_iff_im,← symmetry hl,
    mirror_fixed (by simpa using hz)]

theorem positive_of_raw (hr : (raw L n z).re < 0) : 0 < (clock L n z).re := by
  rw [raw,reciprocal,quadratic_coeff,neg_re,inv_re] at hr
  have hh : 0 < (27/16 * clock L n z : ℂ).re :=
    by
      by_contra! h
      exact not_lt.mpr (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg h (normSq_nonneg _))) hr
  rw [show (27/16:ℂ) = ↑(27/16:ℝ) by push_cast;rfl,re_ofReal_mul] at hh
  linarith

theorem positive (hl : (L : Filter ℕ) ≤ atTop) (hz : z.im = -Real.pi) (m : ℕ) :
    0 < (clock L m z).re := by
  obtain ⟨n,hs,hh,hn⟩ := ((flat hl (show 0 < (1:ℝ)/2 by norm_num) (by norm_num)).and
    ((tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*‖z‖))).and
      (eventually_ge_atTop m))).exists
  have hr : (raw L n z).re < 0 := by
    have hu := (re_le_norm _).trans (hs z (mem_closedBall_zero_iff.mpr (by linarith))).2
    rw [sub_re,sub_re,natCast_re] at hu
    linarith [re_le_norm z]
  have hp := positive_of_raw hr
  clear hs hh hr
  induction n, hn using Nat.le_induction with
  | base => exact hp
  | succ n _ ih =>
    apply ih
    rw [clock_step hl,Qzero,add_re,show (27/16:ℂ) = ↑(27/16:ℝ) by push_cast;rfl,
      re_ofReal_mul,pow_two,mul_re,symmetry_offset hl hz]
    nlinarith

theorem escapes_line (hl : (L : Filter ℕ) ≤ atTop) (hz : z.im = -Real.pi) :
    ∃ n : ℕ, 2 < ‖(quadraticMap (param 0))^[n] (target (clock L 0 z))‖ := by
  let r := 27/16 * (clock L 0 z).re
  have hr : 0 < r := mul_pos (by norm_num) (positive hl hz 0)
  have he : target (clock L 0 z) = start 0 (-((r⁻¹:ℝ):ℂ)) := by
    have hh : ((clock L 0 z).re:ℂ) = clock L 0 z := by
      apply Complex.ext <;> simp [symmetry_offset hl hz]
    rw [start,turn_jet.2.1,ofReal_inv,div_neg,neg_div,neg_neg,div_inv_eq_mul,one_pow,one_mul,
      target,show (r:ℂ) = 27/16*clock L 0 z by unfold r;push_cast;rw [hh],add_comm]
  rw [he]
  exact escapes (inv_pos.mpr hr)

end LeanLibrary.MirrorLine
