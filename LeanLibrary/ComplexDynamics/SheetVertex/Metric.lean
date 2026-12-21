module

public import LeanLibrary.ComplexDynamics.SheetSign.Result

/-! Uniform separation of the unmarked third root from the inverse chamber. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVertex

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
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

theorem third_separated (hv : v ∈ chamber) : 1/3 ≤ ‖v^2+4/3‖ := by
  rcases le_total (v.im^2) 1 with hh|hh
  · apply le_trans _ (Complex.re_le_norm _)
    norm_num [pow_two,mul_re];linarith [sq_nonneg v.re]
  rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/3) (norm_nonneg _),norm2]
  norm_num [sq,mul_re,mul_im]
  have hl := hv.2
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg v.re)
  linarith [sq_nonneg (v.re^2 - v.im^2 + 1),sq_nonneg v.re]

theorem cubic_metric (hu : u ∈ X) :
    ‖RepellingSheet.pre u - sourcePoint‖^2 ≤ 3 * ‖u^2-criticalValue‖ := by
  have hi := on_base hu
  have hp : 1/3 ≤ ‖RepellingSheet.pre u+4/3‖ := third_separated (solves hi).1
  have he : u^2-criticalValue =
      (RepellingSheet.pre u - sourcePoint)^2*(RepellingSheet.pre u + 4/3) := by
    rw [← pre_equation hi,model,criticalValue,sourcePoint];ring
  rw [he,norm_mul,norm_pow]
  linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg ‖RepellingSheet.pre u-sourcePoint‖)]

theorem quadratic_metric (hu : u ∈ X) :
    ‖stepQ u ^ 2 - quadratic criticalValue‖^2 ≤ ‖u^2-criticalValue‖ := by
  have hz : 1 + 27/4 * criticalValue = 0 := by norm_num [criticalValue]
  have he : u^2 - criticalValue = 27/16 * (stepQ u ^ 2 - quadratic criticalValue)^2 := by
    rw [← stepQ_projects hu,Qzero,quadratic,hz,Complex.sqrt_zero,criticalValue];ring
  rw [he,norm_mul,norm_pow]
  norm_num
  nlinarith

end LeanLibrary.SheetVertex
