module

public import LeanLibrary.ComplexDynamics.CylinderChart.Atlas

/-! Three local determination choices for the logarithmic coordinate. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.AnalyticSelection LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

open LeanLibrary.RepellingFatou
variable {Ψ : ℂ → ℂ}
variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ} {A j G H : ℂ → ℂ}

open LeanLibrary.LogarithmicRotation

/-- Argument of the polynomial measured from one of its logarithms. -/
def coord (s w z x : ℂ) := w + Complex.log (model x / model z) / (-kappa * -s)

theorem at_center (hz : z ∈ punctured) : coord s w z z = w := by
  rw [coord,div_self (ModelCollar.model_ne hz.1 hz.2),Complex.log_one,zero_div,add_zero]

theorem coord_analytic (s w : ℂ) (hz : z ∈ punctured) : AnalyticAt ℂ (coord s w z) z := by
  have ha : AnalyticAt ℂ model z :=
    analyticAt_id.mul ((analyticAt_const.add analyticAt_id).pow 2)
  exact analyticAt_const.add (((ha.div_const).clog
    (by rw [div_self (ModelCollar.model_ne hz.1 hz.2)];exact one_mem_slitPlane )).div_const)

theorem coordinate_eq (hs : Sign s) (hw : mark s w ^ 2 = model z)
    (hz : z ∈ punctured) (hx : x ∈ punctured) : mark s (coord s w z x) ^ 2 = model x := by
  rw [mark_square hs] at hw ⊢
  have hk := mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) (neg_ne_zero.mpr (sign_ne hs))
  have hn := ModelCollar.model_ne hz.1 hz.2
  rw [coord,cylinder,CylinderProjection.factor,mul_add,mul_div_cancel₀ _ hk,Complex.exp_add,
    Complex.exp_log (div_ne_zero (ModelCollar.model_ne hx.1 hx.2) hn),← mul_assoc]
  rw [cylinder,CylinderProjection.factor] at hw
  rw [hw,mul_div_cancel₀ _ hn]

def offset : Option Bool → ℂ
  | none => 0
  | some true => 1
  | some false => -1

theorem finite_shifts (hs : Sign s) (hv : v ∈ CubicLog.strip)
    (hu : 0 < u.re ∧ u.re < 3) (he : mark s v ^ 2 = mark s u ^ 2) :
    ∃ b, v = u + offset b := by
  have hn : criticalValue ≠ 0 := by norm_num [criticalValue]
  rw [mark_square hs,mark_square hs,mul_right_inj' hn,cylinder_eq hs] at he
  rcases he with ⟨n,h⟩|⟨n,h⟩
  · have hh := hv.1
    rw [h,sub_re,natCast_re] at hh
    have ht : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith [hu.2])
    interval_cases n
    · exact ⟨none,by simpa [offset] using h⟩
    · exact ⟨some false,by simpa [offset,sub_eq_add_neg] using h⟩
  · rw [eq_sub_iff_add_eq] at h
    have hh := hv.2
    rw [← h,add_re,natCast_re] at hh
    have ht : n < 2 := by exact_mod_cast (show (n:ℝ) < 2 by linarith [hu.1])
    interval_cases n
    · exact ⟨none,by simpa [offset] using h.symm⟩
    · exact ⟨some true,by simpa [offset] using h.symm⟩

end LeanLibrary.CylinderChart
