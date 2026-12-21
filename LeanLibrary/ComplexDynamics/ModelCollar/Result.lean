module

public import LeanLibrary.ComplexDynamics.ModelCollar.Height

/-! Every nonzero point in the fixed collar has an admissible representation. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelCollar

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.CylinderEnd LeanLibrary.CubicLog LeanLibrary.CubicSeam LeanLibrary.CubicClosure LeanLibrary.AlignedReturn LeanLibrary.CriticalEdge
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

theorem integer_period (hs : Sign s) (w : ℂ) (n : ℤ) :
    cylinder s (w+n) = cylinder s w := by
  rw [cylinder,cylinder,CylinderProjection.factor_eq (neg_ne_zero.mpr (sign_ne hs))]
  rcases hs with rfl|rfl
  · exact ⟨-n,by simp⟩
  · exact ⟨n,by simp⟩

theorem fundamental (hs : Sign s) (hz : z ≠ 0) :
    ∃ w ∈ CubicLog.strip, mark s w ^ 2 = z := by
  have hc : criticalValue ≠ 0 := by norm_num [criticalValue]
  let b := Complex.log (z/criticalValue) / (-kappa * -s)
  let n : ℤ := 1 - ⌊b.re⌋
  have hm : b+n ∈ CubicLog.strip := by
    have hh : (b+n).re = b.re + (1 - (⌊b.re⌋:ℝ)) := by simp [n]
    exact ⟨by linarith [Int.floor_le b.re],by linarith [Int.lt_floor_add_one b.re]⟩
  refine ⟨_,hm,?_⟩
  rw [mark_square hs,integer_period hs]
  have hk := mul_ne_zero (neg_ne_zero.mpr kappa_size.2.2) (neg_ne_zero.mpr (sign_ne hs))
  rw [cylinder,CylinderProjection.factor,show -kappa * -s * b = Complex.log (z/criticalValue)
    from mul_div_cancel₀ _ hk,Complex.exp_log (div_ne_zero hz hc),mul_div_cancel₀ _ hc]

theorem model_ne (hz : z ∈ collar) (hn : z ≠ 0) : model z ≠ 0 :=
  mul_ne_zero hn (pow_ne_zero 2 (slitPlane_ne_zero (avoids hz)))

theorem covered (hs : Sign s) (hz : z ∈ collar) (hn : z ≠ 0) :
    ∃ i : Label, ∃ w ∈ cell s i, panel s i w = z := by
  obtain ⟨w,hw,he⟩ := fundamental hs (model_ne hz hn)
  obtain ⟨i,hi⟩ := (fiber hs (mark_mem hs hw)).mp he.symm
  have hh : panel s i w ∈ collar := by rw [panel,← hi];exact hz
  obtain ⟨ha,hb⟩ := in_range hs hw i hh
  exact ⟨i,w,⟨hw,ha.le,hb.imp_left le_of_lt⟩,hi.symm⟩

end LeanLibrary.ModelCollar
