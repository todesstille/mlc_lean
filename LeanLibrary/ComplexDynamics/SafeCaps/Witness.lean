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

theorem bad_probe {K : Set ℂ} {f : ℂ → ℂ} {u x : ℂ} {ε δ : ℝ}
    (h : OuterMap K f) (hu : ‖u‖ = 1) (he : 0 < ε) (hd : 0 < δ)
    (hf : ∃ᶠ t : ℝ in 𝓝[>] 0, ε ≤ dist (outerPoint K f (radialIn u t)) x) :
    ∃ y : ℂ, ε ≤ dist y x ∧ CutNear (outerPoint K f) u y (ε/2) δ := by
  -- BEGIN PROOF
  obtain ⟨t, hdist, hcut⟩ := (hf.and_eventually (radial_probe h hu (half_pos he) hd)).exists
  exact ⟨outerPoint K f (radialIn u t), hdist, hcut⟩
  -- END PROOF

end LeanLibrary.SafeCaps
