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

theorem band_empty {K : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (h : OuterMap K f) (hr : 0 < r)
    (hl : Tendsto (thinRadius r) atTop (𝓝 1)) (hs : ∀ n, r ≤ thinRadius r n) :
    (⋂ n, bandImage K f r n) = ∅ := by
  -- BEGIN PROOF
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro w hw
  have hband : ∀ n : ℕ, outerCoord f w ∈ outerBand (thinRadius r n) := by
    intro n
    obtain ⟨z, hz, rfl⟩ := Set.mem_iInter.mp hw n
    rw [(point_spec h (band_punctured (hr.trans_le (hs n)) hz)).2]
    exact hz
  have hone : 1 ≤ ‖outerCoord f w‖ := le_of_tendsto' hl fun n => (hband n).1.le
  exact (not_lt_of_ge hone) (hband 0).2
  -- END PROOF

end LeanLibrary.VanishingBandArea
