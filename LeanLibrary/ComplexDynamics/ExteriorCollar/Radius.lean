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

theorem depth_radius {z : ℂ} (hz : z ∈ puncturedBall) : ‖z‖ = Real.exp (-(depth z)) := by
  -- BEGIN PROOF
  have hn : z ≠ 0 := by simpa only [mem_singleton_iff] using hz.2
  rw [depth, neg_neg, Real.exp_log (norm_pos_iff.mpr hn)]
  -- END PROOF

end LeanLibrary.ExteriorCollar
