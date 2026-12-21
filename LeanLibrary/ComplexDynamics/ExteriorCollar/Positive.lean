module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer

theorem depth_pos {z : ℂ} (hz : z ∈ puncturedBall) : 0 < depth z := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := fun he ↦ hz.2 (mem_singleton_iff.mpr he)
  exact neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hn) (mem_ball_zero_iff.mp hz.1))
  -- END PROOF

end LeanLibrary.ExteriorCollar
