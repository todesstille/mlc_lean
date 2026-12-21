module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Defs

public section

namespace LeanLibrary.SchlichtReciprocal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura

theorem schwarz_estimate {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 (1/2))) (h0 : g 0 = 0)
    (hb : MapsTo g (ball 0 (1/2)) (closedBall 0 (4/9)))
    {z : ℂ} (hz : ‖z‖ ≤ 1/10) : ‖g z‖ ≤ 8/9 * ‖z‖ := by
  -- BEGIN PROOF
  have hz' : z ∈ ball (0 : ℂ) (1 / 2) :=
    mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num))
  have hb' : MapsTo g (ball 0 (1 / 2)) (closedBall (g 0) (4 / 9)) := by
    simpa only [h0] using hb
  have hest := Complex.dist_le_div_mul_dist_of_mapsTo_ball hg hb' hz'
  simpa only [h0, dist_zero_right, show (4 / 9 : ℝ) / (1 / 2) = 8 / 9 by norm_num] using hest
  -- END PROOF

end LeanLibrary.SchlichtReciprocal
