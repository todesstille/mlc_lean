module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem neighbor_sum {x y : ℂ} (hx : 3/4 ≤ x.re) (hy : 3/4 ≤ y.re) : 3/2 ≤ ‖x+y‖ := by
  -- BEGIN PROOF
  have hn := Complex.re_le_norm (x + y)
  rw [Complex.add_re] at hn
  linarith
  -- END PROOF

end LeanLibrary.ExternalContraction
