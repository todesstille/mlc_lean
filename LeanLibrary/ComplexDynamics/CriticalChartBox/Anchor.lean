module

public import LeanLibrary.ComplexDynamics.CriticalChartBox.Slit

/-! CriticalChartBox — Anchor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalChartBox
open LeanLibrary.CriticalChartStep LeanLibrary.ExteriorStep
open scoped ComplexConjugate
open LeanLibrary.ChildOverlap
open LeanLibrary.ChildLift
open LeanLibrary.PanelCalibration
open LeanLibrary.PanelDisplacement LeanLibrary.LocatedReturn LeanLibrary.MarkedAtlas

open LeanLibrary.PerturbedAtlas LeanLibrary.AnalyticSelection

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.PhysicalFlight LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {U W Z : ℂ → ℂ} {n N m J : ℕ} {B : ℝ} {u : ℕ → ℂ} {k : ℤ} {Q E : Label → ℂ → ℂ} {i j : Label} {H : ℝ} {S : Label → Set ℂ}

variable {V : Set ℂ} {l : ℕ} {K : ℝ}

variable {φ : ℂ → ℂ}
variable {Y : ℂ → ℂ} {A : Set ℂ} {P : ℝ}
variable {S₀ : Set ℂ} {G : ℂ → ℂ}
variable {g j f : ℂ → ℂ}

theorem vertex_length (hg : Tilted f g) (hj : Inverse g j) (hw : w ∈ target) :
    ‖w-1‖ ≤ 0.22 * ‖j w - 27‖ := by
  have hh {e : ℂ} (hd : Direction e) (hw' : j w ∈ wing e) :
      ‖w-1‖ ≤ 0.22 * ‖j w - 27‖ := by
    have hu := (wing_length hg hd hw' (vertex _)).2
    rwa [hj.right hw,hg.marked] at hu
  rcases hj.maps hw with h|h
  · exact hh upper_direction h
  · exact hh lower_direction h

theorem anchor_margin (hg : Tilted f g) (hj : Inverse g j)
    (hw : w.re = 2) (hi : |w.im| = 3) :
    1 < |(j w).im| ∧ 0 < (j w).im * w.im ∧ ‖j w‖ < 260 := by
  have hh : w ∈ target := by change 1 ≤ w.re;linarith
  obtain ⟨hl,hs⟩ := MarkedStrip.strip_ends hg hj hh hw.le (by linarith)
  norm_num at hl hs
  have ht := critical_window hg hj hh hw.le (by linarith)
  have hc := norm_sub_norm_le (j w) (27:ℂ)
  rw [norm_ofNat] at hc
  refine ⟨?_,hs,by linarith⟩
  have ha := Complex.abs_im_le_norm (w-1)
  rw [sub_im,one_im,sub_zero,hi] at ha
  have hu := (ha.trans (vertex_length hg hj hh)).trans
    (mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im (j w-27)) (by norm_num))
  norm_num at hu
  have hd : 0 ≤ ((j w).re-27)*ExteriorStep.upper.re + |(j w).im|/2 := by
    rcases hj.maps hh with h|h
    · have h' := upper_iff.mp h
      norm_num at h'
      linarith [le_abs_self (j w).im]
    · have h' := lower_iff.mp h
      norm_num at h'
      linarith [neg_le_abs (j w).im]
  by_contra! h
  rcases le_total 0 ((j w).re-27) with hv|hv
  · rw [abs_of_nonneg hv] at hu
    linarith
  rw [abs_of_nonpos hv] at hu
  nlinarith [mul_le_mul_of_nonpos_left upper_direction.lo hv]

theorem signed_anchor (hs : Sign s) (hg : Tilted f g) (hj : Inverse g j)
    (hw : w.re = 2) (hi : w.im = -s.re * 3)
    (hc : ‖Y w - physical j w‖ ≤ NormalizedTransit.allowance) :
    s.re * (Y w).im < 0 := by
  have hh : |w.im| = 3 := by rw [hi];rcases hs with rfl|rfl <;> norm_num
  obtain ⟨hl,ht,hu⟩ := anchor_margin hg hj hw hh
  have hv : s.re * (j w).im < -1 := by
    rw [hi] at ht
    rcases hs with rfl|rfl <;> norm_num at ht ⊢
    · rw [abs_of_neg (by linarith : (j w).im < 0)] at hl
      linarith
    · rw [abs_of_pos (by linarith : 0 < (j w).im)] at hl
      linarith
  have hn := inverse_nonzero hj (show w ∈ target by change 1 ≤ w.re;linarith)
  have hp := Complex.normSq_pos.mpr hn
  have hb : normSq (j w) < 260^2 := by rw [normSq_eq_norm_sq];nlinarith [norm_nonneg (j w)]
  have he : s.re * (physical j w).im < -1/20000 := by
    rw [MarkedStrip.physical,Complex.div_im]
    norm_num
    rw [← mul_div_assoc,lt_div_iff₀ hp]
    linarith
  have hd := (abs_im_le_norm _).trans hc
  rw [sub_im] at hd
  norm_num [NormalizedTransit.allowance,RegularOrbit.rad] at hd
  rcases hs with rfl|rfl <;> simp only [one_re,neg_re,one_mul,neg_one_mul] at he ⊢ <;>
    linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]

end LeanLibrary.CriticalChartBox
