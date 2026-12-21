module

public import LeanLibrary.ComplexDynamics.FixedPointSplitting.Defs

public section

namespace LeanLibrary.FixedPointSplitting

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse

theorem origin_fixed {h : ℂ → ℂ} (hh : h ∈ baseClass) (l : ℂ) :
    twist h l 0 = 0 ∧ deriv (twist h l) 0 = l := by
  -- BEGIN PROOF
  have b := base_data hh
  have ha := b.analytic 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1/2))
  have hl : HasDerivAt (fun z : ℂ => l * z) l 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul l
  have hd : HasDerivAt h 1 (l * 0) := by
    rw [mul_zero, ← b.tangent]
    exact ha.differentiableAt.hasDerivAt
  have hcomp := (hd.comp 0 hl).deriv
  change deriv (twist h l) 0 = 1 * l at hcomp
  rw [one_mul] at hcomp
  exact ⟨by simp [twist, b.zero], hcomp⟩
  -- END PROOF

end LeanLibrary.FixedPointSplitting
