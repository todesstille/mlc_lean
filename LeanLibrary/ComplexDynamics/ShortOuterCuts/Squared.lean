module

public import LeanLibrary.ComplexDynamics.ShortOuterCuts.Defs

public section

namespace LeanLibrary.ShortOuterCuts

open Complex Function Filter Set Metric Topology
open scoped Topology
open TauCeti
open LeanLibrary.FullPreimages
open LeanLibrary.InvertedExterior
open LeanLibrary.DiskRadical LeanLibrary.ConformalPullback
open LeanLibrary.ExteriorRiemannMap
open LeanLibrary.OuterCoordinates
open LeanLibrary.OuterBands
open MeasureTheory
open scoped ENNReal
open LeanLibrary.VanishingBandArea
open LeanLibrary.CircularCuts

theorem short_of_square {d ε : ℝ} {a : ℝ≥0∞} (he : 0 < ε)
    (hd : ENNReal.ofReal d ≤ a) (ha : a^2 < (ENNReal.ofReal ε)^2) : d < ε := by
  -- BEGIN PROOF
  by_contra hn
  have hh : ENNReal.ofReal ε ≤ a := (ENNReal.ofReal_le_ofReal (le_of_not_gt hn)).trans hd
  exact ha.not_ge (pow_le_pow_left' hh 2)
  -- END PROOF

end LeanLibrary.ShortOuterCuts
