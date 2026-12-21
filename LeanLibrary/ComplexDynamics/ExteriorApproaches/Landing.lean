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

theorem approach_at_member {K : Set ℂ} {f : ℂ → ℂ} {y : ℂ} {A : ℕ → Set ℂ}
    (h : OuterMap K f) (ha : ShrinkingApproach K A y) {u : ℂ} (hu : u ∈ approachSet f A)
    (hs : ∀ n, IsConnected (outerCoord f '' A n)) :
    OuterApproach (outerPoint K f) u y := by
  -- BEGIN PROOF
  intro ε hε
  obtain ⟨n, hn⟩ := ha.small (ball y ε) (ball_mem_nhds y hε)
  refine ⟨outerCoord f '' A n, (hs n).isPreconnected, ?_, mem_iInter.mp hu n, ?_⟩
  · rintro w ⟨z, hz, rfl⟩
    exact (point_inside h (ha.outside n hz)).1.1
  · rintro w ⟨z, hz, rfl⟩
    rw [(point_inside h (ha.outside n hz)).2]
    exact hn hz
  -- END PROOF

end LeanLibrary.ExteriorApproaches
