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

theorem other_fixed {h : ℂ → ℂ} {l z : ℂ} (hh : h ∈ baseClass) (hn : l ≠ 0)
    (hu : ‖l‖ ≤ 2) (hz : z ∈ localDisk) (hne : z ≠ 0) (hf : twist h l z = z) :
    z = sigma h l := by
  -- BEGIN PROOF
  have hs := (fixed_criterion hh hn hne).mp hf
  have hz' : ‖z‖ < radius / 4 := by
    simpa only [localDisk, mem_ball, dist_zero_right] using hz
  have hr : 0 < radius := by norm_num [radius]
  have hmem : l * z ∈ ball (0 : ℂ) radius := by
    rw [mem_ball, dist_zero_right, norm_mul]
    exact (mul_le_mul_of_nonneg_right hu (norm_nonneg z)).trans_lt (by linarith)
  have hleft := (slope_inverse hh).left hmem
  change localInv (slopeMap h) radius (slopeMap h (l * z)) = l * z at hleft
  rw [sigma, source, ← hs, hleft, mul_div_cancel_left₀ z hn]
  -- END PROOF

end LeanLibrary.FixedPointSplitting
