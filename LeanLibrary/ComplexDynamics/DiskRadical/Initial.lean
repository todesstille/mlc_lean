module

public import LeanLibrary.ComplexDynamics.DiskRadical.Defs

public section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

theorem real_start_ne {z : ℂ} (h : realStart z) : z ≠ 0 ∧ 1 ≤ ‖z‖ := by
  -- BEGIN PROOF
  have hn := h.2.trans (Complex.re_le_norm z)
  exact ⟨norm_pos_iff.mp (zero_lt_one.trans_le hn), hn⟩
  -- END PROOF

end LeanLibrary.DiskRadical
