module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem slope_product {h : ℂ → ℂ} (b : BaseData h) (z : ℂ) : z * slopeMap h z = h z := by
  -- BEGIN PROOF
  simpa only [slopeMap, smul_eq_mul, b.zero, sub_zero] using sub_smul_dslope h 0 z
  -- END PROOF

end LeanLibrary.NearParabolicFamily
