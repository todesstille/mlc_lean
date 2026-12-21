module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Defs

public section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem unit_extended : eball (0 : ℂ) (1 : ℝ≥0∞) = unitBall := by
  -- BEGIN PROOF
  simpa only [ENNReal.ofReal_one, unitBall] using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))
  -- END PROOF

end LeanLibrary.CollarLaurent
