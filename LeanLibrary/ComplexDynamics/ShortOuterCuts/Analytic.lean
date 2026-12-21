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

theorem outer_band_analytic {K : Set ℂ} {f : ℂ → ℂ} {r : ℝ} (h : OuterMap K f) (hr : 0 < r) :
    DifferentiableOn ℂ (outerPoint K f) (outerBand r) ∧ InjOn (outerPoint K f) (outerBand r) := by
  -- BEGIN PROOF
  exact ⟨(point_analytic h).differentiableOn.mono (band_punctured hr),
    (outer_coordinates h).1.injOn.mono (band_punctured hr)⟩
  -- END PROOF

end LeanLibrary.ShortOuterCuts
