module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem slope_bound {h : ℂ → ℂ} {z : ℂ} (h0 : slopeMap h 0 = 1)
    (hp : z * slopeMap h z = h z) (hb : ‖h z‖ ≤ 1296 * ‖z‖) :
    ‖slopeMap h z‖ ≤ 1296 := by
  -- BEGIN PROOF
  by_cases hz : z = 0
  · rw [hz, h0, norm_one]
    norm_num
  · rw [← hp, norm_mul, mul_comm 1296] at hb
    exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hz)
  -- END PROOF

end LeanLibrary.NearParabolicFamily
