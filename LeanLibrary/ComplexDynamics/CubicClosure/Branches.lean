module

public import LeanLibrary.ComplexDynamics.CubicClosure.Inverse

/-! The other two inverse branches, distinguished by the sign of their imaginary part. -/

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

def other (s v : ℂ) := (s*I*Complex.sqrt (discr v)-v)/2

theorem positive_discr (hv : v ∈ closedRegion) : discr v ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  left
  norm_num [sq,mul_re,mul_im,discr]
  nlinarith [hv.2]

theorem other_analytic (s : ℂ) : AnalyticOnNhd ℂ (other s) closedRegion := by
  intro v hv
  have hs := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane
  have hd : AnalyticAt ℂ discr v :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  exact ((analyticAt_const.mul ((hs _ (positive_discr hv)).comp hd)).sub analyticAt_id).div_const

theorem other_relation (hs : Sign s) (v : ℂ) :
    1+v^2+v*other s v+other s v^2 = 0 := by
  have he := Complex.sq_sqrt (discr v)
  unfold other
  rw [discr] at he ⊢
  rcases hs with rfl|rfl <;>
    linear_combination -1/4 * he + (Complex.sqrt (4+3*v^2))^2/4 * I_sq

theorem other_cover (hs : Sign s) (v : ℂ) : cover (other s v) = cover v := by
  unfold cover
  linear_combination (other s v - v)*other_relation hs v

theorem other_neg (s v : ℂ) : other s (-v) = -other (-s) v := by
  unfold other discr
  rw [neg_sq]
  ring

theorem other_sum (s v : ℂ) : other s v + other (-s) v = -v := by
  unfold other;ring

theorem other_sign (hs : Sign s) (hv : v ∈ closedRegion) : 0 < s.re*(other s v).im := by
  have h := congrArg Complex.re (Complex.sq_sqrt (discr v))
  generalize he : Complex.sqrt (discr v) = a at h
  have hp := Complex.sqrt_re_nonneg (discr v)
  rw [he] at hp
  norm_num [sq,mul_re,mul_im,discr] at h
  have hh : v.im^2 < a.re^2 := by nlinarith [hv.2,sq_nonneg a.im]
  rw [other,he]
  rcases hs with rfl|rfl <;> norm_num [mul_im] <;> nlinarith

theorem other_ne (hs : Sign s) (hv : v ∈ closedRegion) :
    other s v ≠ other (-s) v := by
  intro he
  have h := other_sign (flip hs) hv
  rw [← he,neg_re,neg_mul] at h
  linarith [other_sign hs hv]

theorem alternatives (hs : Sign s) (v z : ℂ) :
    1+v^2+v*z+z^2 = 0 ↔ z = other s v ∨ z = other (-s) v := by
  constructor
  · intro h
    have e : (z - other s v)*(z-other (-s) v) = 0 := by
      rw [show other (-s) v = -v-other s v from by linear_combination other_sum s v]
      linear_combination h - other_relation hs v
    simpa [sub_eq_zero] using mul_eq_zero.mp e
  · rintro (rfl|rfl)
    · exact other_relation hs v
    · exact other_relation (flip hs) v

theorem other_eq_of_sign (hs : Sign s) (hv : v ∈ closedRegion)
    (he : 1+v^2+v*z+z^2 = 0) (hh : 0 < s.re*z.im) : z = other s v := by
  rcases (alternatives hs v z).mp he with h|h
  · exact h
  · rw [h] at hh
    have hn := other_sign (flip hs) hv
    rw [neg_re,neg_mul] at hn
    linarith

theorem other_fixed (hs : Sign s) (hv : v ∈ closedRegion) :
    other s v = v ↔ 1+3*v^2 = 0 ∧ 0 < s.re*v.im := by
  constructor
  · intro h
    have he := other_relation hs v
    rw [h] at he
    exact ⟨by linear_combination he, by simpa [h] using other_sign hs hv⟩
  · rintro ⟨he,h⟩
    exact (other_eq_of_sign hs hv (by linear_combination he) h).symm

theorem all_roots (hs : Sign s) (v z : ℂ) :
    cover z = cover v ↔ z = v ∨ z = other s v ∨ z = other (-s) v := by
  rw [← alternatives hs,← sub_eq_zero,show cover z - cover v =
    (z-v)*(1+v^2+v*z+z^2) by unfold cover;ring,mul_eq_zero,sub_eq_zero]

end LeanLibrary.CubicClosure
