module

public import LeanLibrary.ComplexDynamics.CubicSeam.Boundary

/-! The unused third edge always lies on the cut ending at minus one. -/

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

theorem on_cut (hr : (cover v).re = 0) (hh : 0 < s.re*v.im)
    (hi : s.re*(cover v).im < 0) : 1 + v^2 ∉ slitPlane := by
  rw [(cover_parts v).1] at hr
  rw [(cover_parts v).2,← mul_assoc] at hi
  have hn := neg_of_mul_neg_right hi hh.le
  have hx : v.re = 0 := (mul_eq_zero.mp hr).resolve_right (by nlinarith)
  rw [mem_slitPlane_iff]
  norm_num [pow_two,mul_re,mul_im,hx]
  nlinarith

theorem unused (hs : Sign s) (hr : u.re = 0) (hi : s.re*u.im < 0) :
    1 + value s .c u ∉ slitPlane ∧ 1 + value s .b (-u) ∉ slitPlane := by
  have hu : u ∈ half := hr.ge
  have hv : -u ∈ half := by simp [half,hr]
  constructor
  · have he := pick_cover hs .c hu
    exact on_cut (v := pick s .c u) (by rw [he,hr])
      (other_sign hs (principal_spec hu).1) (by rw [he];exact hi)
  · have he := pick_cover hs .b hv
    exact on_cut (v := pick s .b (-u)) (by rw [he,neg_re,hr,neg_zero])
      (other_sign (flip hs) (principal_spec hv).1)
      (by rw [he,neg_re,neg_im,neg_mul_neg];exact hi)

theorem inner_gluing (s : ℂ) (hr : u.re = 0) (hh : u.im^2 ≤ 4/27) :
    value s .a u = value s .a (-u) ∧ value s .b u = value s .c (-u) := by
  simp [value,pick,inner_pair hr hh,other_neg]

theorem outer_gluing (hs : Sign s) (hr : u.re = 0) (hi : s.re*u.im < 0)
    (hh : 4/27 ≤ u.im^2) :
    value s .a u = value s .c (-u) ∧ value s .b u = value s .a (-u) := by
  have hl := outer_pair (flip hs) hr hh (by rw [neg_re,neg_mul];linarith)
  have he := outer_pair hs (u := -u) (by simp [hr]) (by rwa [neg_im,neg_sq])
    (by rw [neg_im,mul_neg];linarith)
  simp [value,pick,hl,he]

end LeanLibrary.CubicSeam
