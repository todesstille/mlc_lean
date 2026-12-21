module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Defs

public section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem circle_series {F : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (ht : r < 1)
    (hf : DifferentiableOn ℂ F (eball (0 : ℂ) (1 : ℝ≥0∞) \ closedBall 0 r)) :
    ∃ a : ℤ → ℂ, HasLaurentSeriesOnAnnulus F a 0 r 1 := by
  -- BEGIN PROOF
  exact (differentiableOn_iff_exists_hasLaurentSeriesOnAnnulus hr.le
    (ENNReal.ofReal_lt_one.mpr ht)).mp hf
  -- END PROOF

end LeanLibrary.CollarLaurent
