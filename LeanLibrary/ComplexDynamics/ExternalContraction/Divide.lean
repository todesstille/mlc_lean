module

public import LeanLibrary.ComplexDynamics.ExternalContraction.Defs

public section

namespace LeanLibrary.ExternalContraction

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants

theorem neighbor_decay {x y t : ℂ} {n : ℕ} (hs : 3/2 ≤ ‖x+y‖)
    (he : (x-y)*(x+y) = t) (ht : ‖t‖ ≤ neighborBound n) :
    ‖x-y‖ ≤ neighborBound (n+1) := by
  -- BEGIN PROOF
  rw [← he, norm_mul] at ht
  have hb := mul_le_mul_of_nonneg_left hs (norm_nonneg (x-y))
  unfold neighborBound at ht ⊢
  rw [pow_succ]
  linarith
  -- END PROOF

end LeanLibrary.ExternalContraction
