module

public import LeanLibrary.ComplexDynamics.CollarLaurent.Defs

public section

namespace LeanLibrary.CollarLaurent

open Complex Function Filter Set Metric Topology
open scoped Topology ENNReal ComplexConjugate
open TauCeti
open LeanLibrary.DiskRadical LeanLibrary.OuterBands LeanLibrary.CircularCuts

theorem split_from_series {F : ℂ → ℂ} {r : ℝ} {a : ℤ → ℂ} (hr : 0 < r) (ht : r < 1)
    (he : eball (0 : ℂ) (1 : ℝ≥0∞) = unitBall)
    (hb : eball (0 : ℂ) (1 : ℝ≥0∞) \ closedBall 0 r = outerBand r)
    (ha : HasLaurentSeriesOnAnnulus F a 0 r 1) :
    SplitOn F (laurentPosPart a 0) (laurentNegPart a 0) r := by
  -- BEGIN PROOF
  refine ⟨hr, ht, he ▸ ha.analyticOnNhd_laurentPosPart, ha.analyticOnNhd_laurentNegPart,
    ha.tendsto_laurentNegPart_cocompact, ?_⟩
  intro z hz
  exact ha.eq_laurentPosPart_add_laurentNegPart (hb.symm ▸ hz)
  -- END PROOF

end LeanLibrary.CollarLaurent
