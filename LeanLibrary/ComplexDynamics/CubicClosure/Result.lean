module

public import LeanLibrary.ComplexDynamics.CubicClosure.Fibers

/-! Critical fibres in the closed half-plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicClosure

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

theorem critical_iff (hu : u ∈ half) :
    1+3*(principal u)^2 = 0 ↔ u^2 = criticalValue := by
  let v := principal u
  have he : (1+3*v^2)^2 * discr v = 27*(u^2-criticalValue) := by
    have hh : cover v = u := (principal_spec hu).2
    rw [← hh]
    unfold cover discr criticalValue;ring
  have hn : discr v ≠ 0 := slitPlane_ne_zero (positive_discr (principal_spec hu).1)
  have he' := congrArg (· = 0) he
  simpa [mul_eq_zero,hn,sub_eq_zero,v] using (Iff.of_eq he')

theorem im_sign (hu : u ∈ half) (s : ℂ) :
    0 < s.re * (principal u).im ↔ 0 < s.re * u.im := by
  let v := principal u
  have hv : v ∈ closedRegion := (principal_spec hu).1
  have he : cover v = u := (principal_spec hu).2
  have h : 0 < 1+3*v.re^2-v.im^2 := by nlinarith [hv.2]
  change 0 < s.re*v.im ↔ _
  rw [← he,(cover_parts _).2,← mul_assoc,mul_pos_iff_of_pos_right h]

theorem merge_right (hs : Sign s) (hu : u ∈ half) :
    other s (principal u) = principal u ↔ u^2 = criticalValue ∧ 0 < s.re*u.im := by
  rw [other_fixed hs (principal_spec hu).1,critical_iff hu,im_sign hu]

theorem merge_left (hs : Sign s) (hu : u ∈ half) :
    other (-s) (principal u) = principal u ↔ u^2 = criticalValue ∧ s.re*u.im < 0 := by
  rw [merge_right (flip hs) hu,neg_re,neg_mul,neg_pos]

theorem same (hs : Sign s) (hu : u ∈ half) (hn : u ≠ 0) (i k : Label) :
    value s i u = value s k u ↔ i = k ∨
      ((i = .a ∧ k = .b ∨ i = .b ∧ k = .a) ∧ u^2 = criticalValue ∧ s.re*u.im < 0) ∨
      ((i = .a ∧ k = .c ∨ i = .c ∧ k = .a) ∧ u^2 = criticalValue ∧ 0 < s.re*u.im) := by
  have he := other_ne hs (principal_spec hu).1
  rw [value_eq hs hu hn]
  cases i <;> cases k <;>
    simp [pick,merge_left hs hu,merge_right hs hu,he,Ne.symm he] <;> rw [eq_comm] <;>
    simp [merge_left hs hu,merge_right hs hu]

end LeanLibrary.CubicClosure
