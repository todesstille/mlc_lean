module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Defs

public section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem mirror_outside {r : ℝ} {z : ℂ} (hr : 0 < r) (hz : z ≠ 0) (hs : ‖z‖ < 1/r) :
    mirrorPoint z ∈ (closedBall (0 : ℂ) r)ᶜ := by
  -- BEGIN PROOF
  rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le, mirrorPoint, norm_inv,
    Complex.norm_conj]
  exact (lt_inv_comm₀ hr (norm_pos_iff.mpr hz)).mpr (by simpa only [one_div] using hs)
  -- END PROOF

end LeanLibrary.CollarLaurent
