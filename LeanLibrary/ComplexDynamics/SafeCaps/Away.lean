module

public import LeanLibrary.ComplexDynamics.SafeCaps.Defs

public section

namespace LeanLibrary.SafeCaps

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
open LeanLibrary.RadialProbe
open LeanLibrary.RadialAccess
open LeanLibrary.DecreasingContinua
open LeanLibrary.ExteriorApproaches
open LeanLibrary.DenseLanding

theorem band_away {K W : Set ℂ} {f : ℂ → ℂ} {x : ℂ} {ε : ℝ}
    (h : OuterMap K f) (ho : IsOpen W) (hi : K \ {x} ⊆ W) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ MapsTo (outerPoint K f) (outerBand r) (W ∪ ball x ε) := by
  -- BEGIN PROOF
  apply outer_band_exists h (ho.union isOpen_ball)
  intro z hz
  by_cases hz' : z = x
  · exact Or.inr (hz'.symm ▸ mem_ball_self he)
  · exact Or.inl (hi ⟨hz, fun hm => hz' (mem_singleton_iff.mp hm)⟩)
  -- END PROOF

end LeanLibrary.SafeCaps
