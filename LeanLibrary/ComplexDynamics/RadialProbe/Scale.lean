module

public import LeanLibrary.ComplexDynamics.RadialProbe.Defs

public section

namespace LeanLibrary.RadialProbe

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
open LeanLibrary.ShortOuterCuts
open LeanLibrary.RadialOscillation
open LeanLibrary.OutwardCaps

theorem shifted_ratio {L : ℝ} (hl : 1 < L) :
    1 < (1+L)/2 ∧ ∀ t b : ℝ, b ∈ Ioo (2*t) ((1+L)/2*(2*t)) →
      b-t ∈ Ioo t (L*t) := by
  -- BEGIN PROOF
  refine ⟨by linarith, ?_⟩
  rintro t b ⟨ht, hb⟩
  refine ⟨show t < b - t by linarith, show b - t < L*t by nlinarith⟩
  -- END PROOF

end LeanLibrary.RadialProbe
