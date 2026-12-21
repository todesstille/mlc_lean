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

theorem sigma_fixed {h : ℂ → ℂ} {l : ℂ} (hh : h ∈ baseClass) (hn : l ≠ 0)
    (hs : SourceData h l) (he : l * sigma h l = source h l) :
    twist h l (sigma h l) = sigma h l := by
  -- BEGIN PROOF
  have hv : slopeMap h (l * sigma h l) = l⁻¹ := by rw [he, hs.value]
  unfold twist
  rw [← slope_product (base_data hh), hv]
  calc
    l * sigma h l * l⁻¹ = (l * l⁻¹) * sigma h l := by ring
    _ = sigma h l := by rw [mul_inv_cancel₀ hn, one_mul]
  -- END PROOF

end LeanLibrary.FixedPointSplitting
