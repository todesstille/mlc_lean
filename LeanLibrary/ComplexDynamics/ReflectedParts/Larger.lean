module

public import LeanLibrary.ComplexDynamics.ReflectedParts.Defs

public section

namespace LeanLibrary.ReflectedParts

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts
open LeanLibrary.CollarLaurent

theorem reciprocal_above {r : ℝ} (hr : 0 < r) (ht : r < 1) :
    closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) (1/r) := by
  -- BEGIN PROOF
  apply closedBall_subset_ball
  exact (lt_div_iff₀ hr).mpr (by simpa only [one_mul] using ht)
  -- END PROOF

end LeanLibrary.ReflectedParts
