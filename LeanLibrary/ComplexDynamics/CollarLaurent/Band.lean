module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Defs

public section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem annulus_eq (r : ℝ) (he : eball (0 : ℂ) (1 : ℝ≥0∞) = unitBall) :
    eball (0 : ℂ) (1 : ℝ≥0∞) \ closedBall 0 r = outerBand r := by
  -- BEGIN PROOF
  ext z
  simp only [he, unitBall, outerBand, Set.mem_sdiff, mem_ball, mem_closedBall,
    dist_zero_right, not_le, mem_setOf_eq, and_comm]
  -- END PROOF

end LeanLibrary.CollarLaurent
