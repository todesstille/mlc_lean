module

public import LeanLibrary.ComplexDynamics.VanishingBandArea.Defs

public section

namespace LeanLibrary.VanishingBandArea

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

theorem area_to_zero {S : ℕ → Set ℂ} (ho : ∀ n, IsOpen (S n)) (hm : Antitone S)
    (hf : volume (S 0) ≠ ∞) (he : (⋂ n, S n) = ∅) :
    Tendsto (fun n => volume (S n)) atTop (𝓝 0) := by
  -- BEGIN PROOF
  simpa only [he, measure_empty, Function.comp_def] using
    (tendsto_measure_iInter_atTop (μ := volume)
      (fun n => (ho n).measurableSet.nullMeasurableSet) hm ⟨0, hf⟩)
  -- END PROOF

end LeanLibrary.VanishingBandArea
