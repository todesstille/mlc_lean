module

public import LeanLibrary.ComplexDynamics.ExternalEscape.Defs

public section

namespace LeanLibrary.ExternalEscape

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity

theorem neg_unit {z : ℂ} : -z ∈ unitBall ↔ z ∈ unitBall := by
  -- BEGIN PROOF
  simp only [unitBall, mem_ball_zero_iff, norm_neg]
  -- END PROOF

end LeanLibrary.ExternalEscape
