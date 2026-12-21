module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem approx_real {x y : ℂ} (hy : realStart y) (hd : ‖x-y‖ ≤ 1/4) : 3/4 ≤ x.re := by
  -- BEGIN PROOF
  have hb := Complex.re_le_norm (y-x)
  rw [Complex.sub_re, norm_sub_rev y x] at hb
  linarith [hy.2]
  -- END PROOF

end LeanLibrary.ExternalContraction
