module

public import LeanLibrary.ComplexDynamics.CubicSeam.Result

/-! A half exponential for the marked model cubic, in either orientation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicLog

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
open LeanLibrary.SheetVertex
open LeanLibrary.SheetSign LeanLibrary.MarkedBlock
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

open LeanLibrary.LogarithmicRotation
open scoped Real

/-- The fundamental strip, with both vertical sides. -/
def strip := {w : ℂ | 1 ≤ w.re ∧ w.re ≤ 2}

def phase (s w : ℂ) := (π:ℂ)*I*s*(w-1)
def mark (s w : ℂ) := -s*I*(Real.sqrt (4/27):ℂ)*Complex.exp (phase s w)
def radius (s w : ℂ) := Real.sqrt (4/27)*Real.exp (-π*(s.re*w.im))

theorem mark_analytic (s w : ℂ) : AnalyticAt ℂ (mark s) w :=
  analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp

theorem radius_pos (s w : ℂ) : 0 < radius s w := by unfold radius;positivity

theorem phase_parts (hs : Sign s) (w : ℂ) :
    (phase s w).re = -π*(s.re*w.im) ∧ (phase s w).im = s.re*(π*(w.re-1)) := by
  rcases hs with rfl|rfl <;> simp [phase,mul_re,mul_im]

theorem mark_parts (hs : Sign s) (w : ℂ) :
    (mark s w).re = radius s w * Real.sin (π*(w.re-1)) ∧
    s.re*(mark s w).im = -radius s w * Real.cos (π*(w.re-1)) := by
  have ⟨hr,hi⟩ := phase_parts hs w
  unfold mark radius
  simp only [mul_re,mul_im,neg_re,neg_im,I_re,I_im,ofReal_re,ofReal_im,exp_re,exp_im,hr,hi]
  rcases hs with rfl|rfl <;> simp <;> constructor <;> ring

theorem mark_mem (hs : Sign s) (hw : w ∈ strip) : mark s w ∈ half := by
  have h : π*(w.re-1) ≤ π := by nlinarith [hw.2,Real.pi_pos]
  change 0 ≤ (mark s w).re
  rw [(mark_parts hs w).1]
  exact mul_nonneg (radius_pos s w).le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hw.1)) h)

theorem mark_pos (hs : Sign s) (hw : 1 < w.re) (hv : w.re < 2) : 0 < (mark s w).re := by
  rw [(mark_parts hs w).1]
  exact mul_pos (radius_pos s w) (Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos (sub_pos.mpr hw)) (by nlinarith [Real.pi_pos]))

theorem half_turn (hs : Sign s) : Complex.exp (π*I*s) = -1 := by
  rcases hs with rfl|rfl <;> simp [Complex.exp_pi_mul_I,Complex.exp_neg]

theorem change_side (hs : Sign s) (w : ℂ) : mark s (w+1) = -mark s w := by
  have he : phase s (w+1) = phase s w + π*I*s := by unfold phase;ring
  rw [mark,mark,he,Complex.exp_add,half_turn hs];ring

theorem mark_square (hs : Sign s) (w : ℂ) : mark s w ^ 2 = criticalValue * cylinder s w := by
  have he : Complex.exp (phase s w)^2 = cylinder s w := by
    have e : phase s w + phase s w = -kappa * -s * w - (π*I*s+π*I*s) := by
      unfold phase kappa;ring
    rw [sq,← Complex.exp_add,e,Complex.exp_sub,Complex.exp_add,half_turn hs]
    simp [cylinder,CylinderProjection.factor]
  have hr : (Real.sqrt (4/27):ℂ)^2 = (4:ℂ)/27 := by
    rw [← ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [mark,mul_pow,he,mul_pow,hr,mul_pow,I_sq,neg_sq,criticalValue]
  rcases hs with rfl|rfl <;> ring

theorem mark_ne (hs : Sign s) (w : ℂ) : mark s w ≠ 0 := by
  have hc : cylinder s w ≠ 0 := Complex.exp_ne_zero _
  intro h;have e := mark_square hs w
  rw [h,zero_pow (by decide : (2:ℕ) ≠ 0)] at e
  exact mul_ne_zero (show criticalValue ≠ 0 by norm_num [criticalValue]) hc e.symm

end LeanLibrary.CubicLog
