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

theorem square_iter_limit {z : ℂ} (hz : z ∈ unitBall) : Tendsto (fun n => squareIter n z) atTop (𝓝 0) := by
  -- BEGIN PROOF
  have hn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  -- END PROOF

end LeanLibrary.ExternalEscape
