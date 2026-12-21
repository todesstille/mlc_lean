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

theorem approach_nested {A : ℕ → Set ℂ} (f : ℂ → ℂ) (hm : Antitone A) :
    Antitone (fun n => closure (outerCoord f '' A n)) := by
  -- BEGIN PROOF
  intro i j hij
  exact closure_mono (image_mono (hm hij))
  -- END PROOF

end LeanLibrary.ExteriorApproaches
