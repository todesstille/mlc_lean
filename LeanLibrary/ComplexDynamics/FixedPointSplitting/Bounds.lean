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

theorem sigma_bounds {h : ℂ → ℂ} {l : ℂ} (hs : SourceData h l)
    (he : l * sigma h l = source h l) (hb : 1/2 ≤ ‖l‖) (hu : ‖l‖ ≤ 2)
    (ht : ‖l-1‖ < radius/32) :
    sigma h l ∈ localDisk ∧ ‖l-1‖ ≤ 16 * ‖sigma h l‖ ∧ ‖sigma h l‖ ≤ 6 * ‖l-1‖ := by
  -- BEGIN PROOF
  have hnorm : ‖source h l‖ = ‖l‖ * ‖sigma h l‖ := by rw [← he, norm_mul]
  have hpos := norm_nonneg (sigma h l)
  have hlo := mul_le_mul_of_nonneg_right hb hpos
  have hup := mul_le_mul_of_nonneg_right hu hpos
  have hsmall : ‖sigma h l‖ ≤ 6 * ‖l-1‖ := by linarith [hs.upper]
  have hlarge : ‖l-1‖ ≤ 16 * ‖sigma h l‖ := by linarith [hs.lower]
  refine ⟨mem_ball_zero_iff.mpr ?_, hlarge, hsmall⟩
  have hrad : 0 < radius := by norm_num [radius]
  linarith
  -- END PROOF

end LeanLibrary.FixedPointSplitting
