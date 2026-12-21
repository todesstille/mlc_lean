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

theorem wolff_budget {ε L : ℝ} (he : 0 < ε) (hl : 1 < L) :
    ∃ η : ℝ≥0∞, 0 < η ∧ ∀ v : ℝ≥0∞, v < η →
      ENNReal.ofReal (2*Real.pi) * v <
      (ENNReal.ofReal ε)^2 * ENNReal.ofReal (Real.log L) := by
  -- BEGIN PROOF
  have hp := ENNReal.mul_pos_iff.mpr
    ⟨ENNReal.pow_pos (ENNReal.ofReal_pos.mpr he) 2, ENNReal.ofReal_pos.mpr (Real.log_pos hl)⟩
  refine ⟨(ENNReal.ofReal ε)^2 * ENNReal.ofReal (Real.log L) / ENNReal.ofReal (2*Real.pi),
    ENNReal.div_pos hp.ne' ENNReal.ofReal_ne_top, ?_⟩
  exact fun _ hv => ENNReal.mul_lt_of_lt_div' hv
  -- END PROOF

end LeanLibrary.ShortOuterCuts
