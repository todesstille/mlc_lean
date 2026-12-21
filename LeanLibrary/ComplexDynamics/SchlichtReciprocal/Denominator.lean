module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem centered_denom {w : ℂ} (h : ‖w‖ ≤ 9/4) : (81/16 : ℂ) - w ≠ 0 := by
  -- BEGIN PROOF
  intro he
  rw [← sub_eq_zero.mp he, norm_div] at h
  norm_num at h
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
