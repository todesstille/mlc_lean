module

public import LeanLibrary.ComplexDynamics.CriticalPair.Result

/-! Strict exclusion of the forward wedge by the attracting coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedBlock

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CriticalPair LeanLibrary.TiltedFatou
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

/-- The two normalized coordinates used to label the first preimages. -/
structure Data (f : ℂ → ℂ) (S : Set ℂ) (A j g G H : ℂ → ℂ) : Prop where
  inverse : Pair f S g G H
  tilted : Tilted f A
  chart : Inverse A j
  strip : Strip f j
  physical_map : Parametrization f (physical j)

theorem data_exists (hf : Based f S) : ∃ A j g G H, Data f S A j g G H := by
  obtain ⟨A,j,ha,hj,hs,hp⟩ := parabolic_strip hf.base
  obtain ⟨g,G,H,hi⟩ := pair_exists hf
  exact ⟨A,j,g,G,H,hi,ha,hj,hs,hp⟩

theorem outside_wedge (hz : ¬clear 27 z) :
    z ∈ wing ExteriorStep.upper ∧ |z.im| ≤ z.re-27 := by
  unfold clear at hz
  have hh : |z.im| ≤ z.re-27 := by
    have hs : 1 ≤ Real.sqrt 3 := by norm_num [Real.le_sqrt]
    linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg z.im)]
  refine ⟨upper_iff.mpr ?_,hh⟩
  rw [sub_re,sub_im,re_ofNat,im_ofNat,sub_zero]
  linarith [mul_le_mul_of_nonneg_left upper_direction.lo
    (by linarith [abs_nonneg z.im] : 0 ≤ z.re-27),neg_le_abs z.im,abs_nonneg z.im]

theorem wedge_strict (ha : Tilted f A) (hz : ¬clear 27 z) (hn : z ≠ 27) :
    1 < (A z).re := by
  obtain ⟨hs,hi⟩ := outside_wedge hz
  have hp : 0 < z.re-27 := by
    by_contra! h
    exact hn (Complex.ext (by rw [re_ofNat];linarith [abs_nonneg z.im])
      (by rw [im_ofNat];exact abs_nonpos_iff.mp (hi.trans h)))
  obtain ⟨x,hx,he⟩ := wing_re ha upper_direction hs
  rw [mul_re,sub_re,sub_im,re_ofNat,im_ofNat,sub_zero] at he
  have hh := ha.real upper_direction hx
  have hm := mul_le_mul (ha.slope upper_direction hx) hi (abs_nonneg _)
    (by linarith : 0 ≤ 0.72*(deriv A x).re)
  rw [← abs_mul] at hm
  linarith [le_abs_self ((deriv A x).im*z.im),mul_pos (by linarith : 0 < (deriv A x).re) hp]

theorem projected (f : ℂ → ℂ) (z : ℂ) : F f (-4/z) = -4/f z := by
  rw [F,div_div_cancel₀ (by norm_num : (-4:ℂ) ≠ 0)]

theorem unproject (j : ℂ → ℂ) (w : ℂ) : -4/physical j w = j w := by
  rw [physical,div_div_cancel₀ (by norm_num : (-4:ℂ) ≠ 0)]

def rectangle := {w : ℂ | 1 ≤ w.re ∧ w.re ≤ 2 ∧ |w.im| ≤ 13}

variable (d : Data f S A j g G H)

include d in
theorem Data.base : f ∈ baseClass := d.inverse.branch.based.base

include d in
theorem Data.first_clear (hw : w ∈ target) (hr : w.re ≤ 2)
    (he : f x = physical j w) (hn : x ≠ criticalValue) : clear 27 (-4/x) := by
  by_contra hh
  have ha := (sector_step d.base d.tilted (z := -4/x) (Or.inl (outside_wedge hh).1)).2
  rw [projected,he,unproject,d.chart.right hw] at ha
  have hx : -4/x ≠ 27 := by
    intro ht
    apply hn
    rw [← div_div_cancel₀ (a := (-4:ℂ)) (b := x) (by norm_num),ht]
    norm_num [criticalValue]
  have hc := congrArg Complex.re ha
  rw [add_re,one_re] at hc
  linarith [wedge_strict d.tilted hh hx]

include d in
theorem Data.second_clear (hw : w ∈ target) (hr : w.re ≤ 2)
    (he : f (f x) = physical j w) : clear 27 (-4/x) := by
  by_contra hh
  obtain ⟨hl,ha⟩ := sector_step d.base d.tilted (z := -4/x) (Or.inl (outside_wedge hh).1)
  have hb := (sector_step d.base d.tilted hl).2
  rw [ha,projected,projected,he,unproject,d.chart.right hw] at hb
  have hm : 1 ≤ (A (-4/x)).re := by
    by_cases hz : -4/x = 27
    · rw [hz,d.tilted.marked,one_re]
    exact (wedge_strict d.tilted hh hz).le
  have hc := congrArg Complex.re hb
  rw [add_re,add_re,one_re] at hc
  linarith

end LeanLibrary.MarkedBlock
