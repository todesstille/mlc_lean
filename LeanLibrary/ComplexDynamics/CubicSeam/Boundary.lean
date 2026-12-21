module

public import LeanLibrary.ComplexDynamics.CubicClosure.Result

/-! The imaginary boundary of the closed principal branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CubicSeam

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

theorem boundary_dichotomy (hv : v ∈ closedRegion) (hu : (cover v).re = 0) :
    v.re = 0 ↔ (cover v).im^2 ≤ 4/27 := by
  rw [(cover_parts v).1] at hu
  rw [(cover_parts v).2]
  constructor
  · intro hx
    rw [hx]
    have hh : 3*v.im^2 ≤ 1 := by simpa [hx] using hv.2
    have hn := mul_nonneg (show 0 ≤ 4 - 3*v.im^2 by linarith) (sq_nonneg (1-3*v.im^2))
    linarith
  · intro h
    by_contra hn
    have he := (mul_eq_zero.mp hu).resolve_left hn
    have ht : 1/3 < v.im^2 := by linarith [sq_pos_of_ne_zero hn]
    rw [mul_pow] at h
    have hs : 2/3 < 1+3*v.re^2-v.im^2 := by linarith
    have hb := mul_lt_mul_of_pos_right ht (sq_pos_of_pos (by linarith :
      0 < 1+3*v.re^2-v.im^2))
    nlinarith

theorem principal_zero (hr : u.re = 0) : (principal u).re = 0 ↔ u.im^2 ≤ 4/27 := by
  obtain ⟨hv,he⟩ := principal_spec (show u ∈ half from hr.ge)
  simpa only [he] using boundary_dichotomy hv (by rw [he,hr])

theorem inner_pair (hr : u.re = 0) (hh : u.im^2 ≤ 4/27) :
    principal (-u) = -principal u := by
  have he := (principal_zero hr).mpr hh
  obtain ⟨hv,hv'⟩ := principal_spec (show u ∈ half from hr.ge)
  refine principal_unique ⟨by rw [neg_re,he,neg_zero],?_⟩ (by rw [cover_neg,hv'])
  rw [neg_re,neg_im,neg_sq,neg_sq]
  exact hv.2

theorem critical_boundary (hr : u.re = 0) :
    u^2 = criticalValue ↔ u.im^2 = 4/27 := by
  norm_num [Complex.ext_iff,criticalValue,pow_two,mul_re,mul_im,hr]

theorem outer_pair (hs : Sign s) (hr : u.re = 0) (hh : 4/27 ≤ u.im^2)
    (hi : 0 < s.re*u.im) :
    other s (principal u) = -principal (-u) := by
  have hu : u ∈ half := hr.ge
  have hv : -u ∈ half := by simp [half,hr]
  rcases hh.eq_or_lt with he|ht
  · rw [(merge_right hs hu).mpr ⟨(critical_boundary hr).mpr he.symm,hi⟩,
      inner_pair hr he.symm.le,neg_neg]
  have hn : -principal (-u) ≠ principal u := by
    intro he
    have hh := congrArg Complex.re he
    rw [neg_re] at hh
    have hp := (principal_spec hu).1.1
    have hq := (principal_spec hv).1.1
    exact ht.not_ge ((principal_zero hr).mp (by linarith))
  have he : cover (-principal (-u)) = cover (principal u) := by
    rw [cover_neg,(principal_spec hv).2,(principal_spec hu).2,neg_neg]
  have h := (all_roots hs _ _).mp he
  rcases h.resolve_left hn with ha|ha
  · exact ha.symm
  have hi' : 0 < (-s).re*(-u).im := by rw [neg_im,neg_re,neg_mul_neg];exact hi
  have hx := (im_sign hv _).mpr hi'
  have hy := other_sign (flip hs) (principal_spec hu).1
  rw [← ha,neg_im,mul_neg] at hy
  linarith

end LeanLibrary.CubicSeam
