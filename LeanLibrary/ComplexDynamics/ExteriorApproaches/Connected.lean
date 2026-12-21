module

public import LeanLibrary.ComplexDynamics.ExteriorApproaches.Defs

public section

namespace LeanLibrary.ExteriorApproaches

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

theorem approach_connected {K : Set ℂ} {f : ℂ → ℂ} {y : ℂ} {A : ℕ → Set ℂ}
    (h : OuterMap K f) (ha : ShrinkingApproach K A y) (n : ℕ) :
    IsConnected (outerCoord f '' A n) := by
  -- BEGIN PROOF
  exact (ha.connected n).image (outerCoord f)
    ((coordinate_analytic h).continuousOn.mono (ha.outside n))
  -- END PROOF

end LeanLibrary.ExteriorApproaches
