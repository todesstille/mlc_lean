module

public import LeanLibrary.ComplexDynamics.MarkedCenter.Patch
public import LeanLibrary.ComplexDynamics.InnerMultiplier.Result

/-! MarkedCenter — Gap. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedCenter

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

theorem upper_side (ht : param (angle n t) ∈ RotationSheets.outside) :
    t.im ≤ 0 := by
  by_contra! h
  have hh : 0 < (angle n t).im := by
    have hn : (n:ℂ)-t ≠ 0 := by
      intro he
      have hh := congrArg Complex.im he
      rw [sub_im,natCast_im,zero_im] at hh
      linarith
    rw [angle,inv_im,sub_im,natCast_im]
    exact div_pos (by linarith) (normSq_pos.mpr hn)
  apply ht.1.2
  rw [cardioid_image]
  exact ⟨_,turn_inside hh,rfl⟩

theorem upper_gap (hr : 0 ≤ r) (hc : ContinuousOn g (patch r)) (he : g 1 = -1)
    (hz : ∀ w ∈ patch r, param (angle n (g w)) ∈ RotationSheets.outside)
    (hb : ∀ w ∈ patch r, ‖g w+1‖ ≤ B)
    (hδ : 0 < ε) (hg : ∀ z : ℂ, |z.re| ≤ B+1 →
      |z.im+Real.pi| ≤ ε → param (angle n z) ∉ mandelbrotSet) :
    ∀ w ∈ patch r, -Real.pi+ε < (g w).im ∧ (g w).im ≤ 0 := by
  have h₁ : (1:ℂ) ∈ patch r := Or.inr ⟨1,right_mem_Icc.mpr zero_le_one,ofReal_one⟩
  have hh (w) (hw : w ∈ patch r) : ε < |(g w).im+Real.pi| := by
    have hm := (abs_re_le_norm _).trans (hb w hw)
    rw [add_re,one_re] at hm
    have hs := abs_le.mp hm
    have hx : |(g w).re| ≤ B+1 := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    exact lt_of_not_ge (fun h => hg _ hx h (hz w hw).1.1)
  have hπ := hh 1 h₁
  rw [he,neg_im,one_im,neg_zero,zero_add,abs_of_pos Real.pi_pos] at hπ
  intro w hw
  refine ⟨?_,upper_side (hz _ hw)⟩
  by_contra! hu
  obtain ⟨v,hv,hv'⟩ := (patch_connected hr).isPreconnected.intermediate_value
    hw h₁ (Complex.continuous_im.comp_continuousOn hc) (show -Real.pi+ε ∈
      Icc (g w).im (g 1).im from ⟨hu,by rw [he,neg_im,one_im];linarith⟩)
  have hm := hh v hv
  change (g v).im = _ at hv'
  rw [hv',show -Real.pi+ε+Real.pi = ε by ring,abs_of_pos hδ] at hm
  exact lt_irrefl _ hm

theorem center_value (hg : Inside (n+1) D (root n) g) :
    picture n (phase n g 0) = -8/27 := by
  have hh : (quadraticMap (param (g 0)))^[n+1] 0 = 0 := by
    rw [← hg.center]
    exact isPeriodicPt_minimalPeriod _ _
  have he := orbit_picture n (phase n g 0)
  rw [show angle n (phase n g 0) = g 0 by rw [angle,phase,sub_sub_cancel,inv_inv],hh] at he
  have hn := (mul_eq_zero.mp he.symm).resolve_left (Complex.exp_ne_zero _)
  unfold MirrorLine.target at hn
  linear_combination 16/27 * hn

end LeanLibrary.MarkedCenter
