module

public import LeanLibrary.ComplexDynamics.CubicLog.Mark

/-! Integer shifts and the two marked vertices of the log strip. -/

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

theorem ordered (hw : w ∈ strip) (hv : v ∈ strip) :
    (∃ n : ℕ, w = v - n) ↔ v = w ∨ v = w + 1 := by
  constructor
  · rintro ⟨n,h⟩
    rw [eq_sub_iff_add_eq] at h
    have hh := hw.1
    have he := hv.2
    rw [← h,add_re,natCast_re] at he
    have hn : n ≤ 1 := by exact_mod_cast (show (n:ℝ) ≤ 1 by linarith)
    interval_cases n
    · left;simpa using h.symm
    · right;simpa using h.symm
  · rintro (rfl|rfl)
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩

theorem on_strip (hs : Sign s) (hw : w ∈ strip) (hv : v ∈ strip) :
    mark s w ^ 2 = mark s v ^ 2 ↔ v = w ∨ v = w + 1 ∨ w = v + 1 := by
  have hn : criticalValue ≠ 0 := by norm_num [criticalValue]
  rw [mark_square hs,mark_square hs,mul_right_inj' hn,cylinder_eq hs,
    ordered hw hv,ordered hv hw,eq_comm (a := w) (b := v)]
  tauto

theorem left (hs : Sign s) (hx : w.re = 1) :
    (mark s w).re = 0 ∧ s.re*(mark s w).im < 0 := by
  rw [(mark_parts hs w).1,(mark_parts hs w).2,hx]
  simp [radius_pos]

theorem right (hs : Sign s) (hx : w.re = 2) :
    (mark s w).re = 0 ∧ 0 < s.re*(mark s w).im := by
  rw [(mark_parts hs w).1,(mark_parts hs w).2,hx,show (2:ℝ)-1=1 by norm_num]
  simp [radius_pos]

theorem vertices (hs : Sign s) (hw : w ∈ strip) :
    mark s w ^ 2 = criticalValue ↔ w = 1 ∨ w = 2 := by
  have he : mark s 1 ^ 2 = criticalValue := by
    rw [mark_square hs,cylinder,CylinderProjection.factor,mul_one,neg_mul_neg,kappa]
    rw [show 2*(π:ℂ)*I*s = π*I*s + π*I*s by ring,Complex.exp_add,half_turn hs];ring
  have hn : (1:ℂ) ≠ w + 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [one_re,add_re,one_re] at hh
    linarith [hw.1]
  rw [← he,eq_comm,on_strip hs (show (1:ℂ) ∈ strip by norm_num [strip]) hw]
  norm_num [hn]

theorem left_threshold (hs : Sign s) (hx : w.re = 1) :
    ((mark s w).im^2 ≤ 4/27 ↔ 0 ≤ s.re*w.im) ∧
    (4/27 ≤ (mark s w).im^2 ↔ s.re*w.im ≤ 0) := by
  have he := (mark_parts hs w).2
  rw [hx,sub_self,mul_zero,Real.cos_zero,mul_one] at he
  have he' : (mark s w).im^2 = radius s w ^ 2 := by
    have hh := congrArg (· ^ 2) he
    rw [mul_pow,neg_sq] at hh
    rcases hs with rfl|rfl <;> simpa using hh
  have h : 0 < (4:ℝ)/27 := by norm_num
  rw [he',radius,mul_pow,Real.sq_sqrt h.le,sq,← Real.exp_add,
    mul_le_iff_le_one_right h,le_mul_iff_one_le_right h,Real.exp_le_one_iff,
    Real.one_le_exp_iff]
  have hp := Real.pi_pos
  constructor <;> constructor <;> intro ha <;> nlinarith

end LeanLibrary.CubicLog
