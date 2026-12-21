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

theorem approach_compact {K : Set ℂ} {f : ℂ → ℂ} {y : ℂ} {A : ℕ → Set ℂ}
    (h : OuterMap K f) (ha : ShrinkingApproach K A y) (n : ℕ) :
    IsCompact (closure (outerCoord f '' A n)) ∧ closure (outerCoord f '' A n) ⊆ closedBall (0 : ℂ) 1 := by
  -- BEGIN PROOF
  have himg : outerCoord f '' A n ⊆ closedBall (0 : ℂ) 1 := by
    rintro z ⟨w, hw, rfl⟩
    exact ball_subset_closedBall (point_inside h (ha.outside n hw)).1.1
  have hsub := closure_minimal himg isClosed_closedBall
  exact ⟨(isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure hsub, hsub⟩
  -- END PROOF

end LeanLibrary.ExteriorApproaches
