module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem linear_bound {h : ℂ → ℂ} (b : BaseData h) {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1/2)) :
    ‖h z‖ ≤ 1296 * ‖z‖ := by
  -- BEGIN PROOF
  have hm : MapsTo h (ball 0 (1 / 2)) (closedBall (h 0) 648) := by
    rw [b.zero]
    exact fun w hw => mem_closedBall_zero_iff.mpr (b.bounded w hw)
  have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball b.analytic.differentiableOn hm hz
  simpa only [b.zero, dist_zero_right, show (648 : ℝ) / (1 / 2) = 1296 by norm_num] using he
  -- END PROOF

end LeanLibrary.NearParabolicFamily
