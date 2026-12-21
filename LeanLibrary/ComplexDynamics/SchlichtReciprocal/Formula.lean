module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem ratio_formula {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hz : z ≠ 0) :
    ratio f z = z / f z := by
  -- BEGIN PROOF
  rw [ratio, dslope_of_ne f hz, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
