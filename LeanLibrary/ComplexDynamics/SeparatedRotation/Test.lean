module

public import LeanLibrary.ComplexDynamics.SeparatedRotation.Obstruction

/-! A finite rational test for the rotation obstruction. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SeparatedRotation

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

variable {a c R : ℝ}

def poly (x : ℝ) := ∑ i ∈ Finset.range 9, x^i / ↑i.factorial

def cost (x : ℝ) := (1/0.9999^2 + x/2)/2

theorem upper_tail (hf : IsSchlicht f) (hn : w ≠ 0) (ho : f (-w) = -f w)
    (hr : ‖w‖^2 ≤ R) (hu : R ≤ 0.8) (ha : 0 ≤ a)
    (he : 1+R/0.9999^2 < poly a * (1-R/0.9999^2)) :
    ‖tail f w‖ ≤ cost a := by
  have hw : ‖w‖ < 0.9999 := by nlinarith
  have ht := odd_tail hf hw (by norm_num) hn ho
  have hp : poly a ≤ Real.exp a := Real.sum_le_exp_of_nonneg ha 9
  have hm : 0 < 1-‖w‖^2/0.9999^2 := by norm_num;linarith
  have hl : 0 < 1+‖w‖^2/0.9999^2 := by positivity
  have hx : 1+‖w‖^2/0.9999^2 < Real.exp a * (1-‖w‖^2/0.9999^2) := by
    have hc := mul_le_mul hp (show 1-R/0.9999^2 ≤ 1-‖w‖^2/0.9999^2 by
      norm_num;linarith) (by norm_num;linarith) (Real.exp_pos _).le
    linarith [div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 0.9999^2)]
  have hs := (Real.log_lt_iff_lt_exp (div_pos hl hm)).mpr ((div_lt_iff₀ hm).mpr hx)
  rw [Real.log_div hl.ne' hm.ne'] at hs
  unfold cost
  unfold energy at ht
  linarith

theorem test (hf : IsSchlicht f) (ht : t ∈ disk)
    (hr : ‖t‖ ≤ R) (hu : R ≤ 0.8) (ha : 0 ≤ a)
    (he : 1+R/0.9999^2 < poly a * (1-R/0.9999^2))
    (hc : 2*R*(cost a)^2 < c+1) (hl : c*‖t‖ ≤ t.re) :
    f t ∈ slitPlane := by
  by_contra hh
  obtain ⟨g,w,hg,hn,ho,hw,hb⟩ := obstruction hf ht hh
  have hk := upper_tail hg hn ho (hw.trans_le hr) hu ha he
  have hm := mul_le_mul hr (pow_le_pow_left₀ (norm_nonneg _) hk 2)
    (sq_nonneg _) ((norm_nonneg t).trans hr)
  have he' : 2*‖t‖*‖tail g w‖^2 < c+1 := by linarith
  linarith [mul_lt_mul_of_pos_left he' (norm_pos_iff.mpr ht.1)]

end LeanLibrary.SeparatedRotation
