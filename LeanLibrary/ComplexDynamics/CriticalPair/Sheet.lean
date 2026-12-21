module

public import LeanLibrary.ComplexDynamics.PullbackPair.Result

/-! The marked square-root section in the physical plane. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalPair

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.PullbackPair LeanLibrary.SeparatedRotation
open LeanLibrary.SectorPullback LeanLibrary.OddRotation
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.ExteriorStep
open Dynamics LeanLibrary.ParabolicInfinity LeanLibrary.AbelContinuation
open LeanLibrary.SheetEscape LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

/-- The sheet with positive imaginary part. Its square is the physical point. -/
def up (y : ℂ) := I * Complex.sqrt (-y)

theorem up_sq (y : ℂ) : up y ^ 2 = y := by
  rw [up,mul_pow,I_sq,Complex.sq_sqrt,neg_one_mul,neg_neg]

theorem up_pos (hy : -y ∈ slitPlane) : 0 < (up y).im := by
  rw [up,I_mul_im]
  exact (Complex.sqrt_re_pos_iff _).mpr hy

theorem up_eq (hy : -y ∈ slitPlane) (hu : 0 < u.im) (he : u^2 = y) : up y = u := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((up_sq y).trans he.symm) with h|h
  · exact h
  have hc := up_pos hy
  rw [h,neg_im] at hc;linarith

theorem up_analytic (hy : -y ∈ slitPlane) : AnalyticAt ℂ up y :=
  analyticAt_const.mul (((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane) _ hy).comp
    (f := fun z => -z) analyticAt_id.neg)

theorem up_project (y : ℂ) : project (up y) = -4/y := by rw [project,up_sq]

def band := {y : ℂ | sectorImage y ∧ ‖-4/y‖ ≤ 266}

theorem band_allowed (hy : y ∈ band) : allowed y := ⟨safe_sector hy.1,hy.2⟩

theorem mark_mem : criticalValue ∈ band := by
  have he : -4/criticalValue = 27 := by norm_num [criticalValue]
  exact ⟨by rw [sectorImage,he];exact Or.inl (vertex _),by rw [he]; norm_num⟩

theorem band_window : band ⊆ insert criticalValue CriticalInverse.window :=
  fun _ hy => or_iff_not_imp_left.mpr fun hn => hy.1.window hn

theorem band_continuous : ContinuousOn cubic band := by
  intro y hy
  by_cases hn : y = criticalValue
  · subst y;exact cubic_boundary.insert.mono band_window
  exact (cubic_analytic _ (hy.1.window hn).1).continuousAt.continuousWithinAt

end LeanLibrary.CriticalPair
