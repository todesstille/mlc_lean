module

public import LeanLibrary.ComplexDynamics.RadialAccess.Defs

public section

namespace LeanLibrary.RadialAccess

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

theorem approach_scale {u : ℂ} {A : Set ℂ} (hu : ‖u‖ = 1) (hi : A ⊆ unitBall)
    (hc : u ∈ closure A) : ∃ δ : ℝ, 0 < δ ∧ ∃ z ∈ A, z ∉ ball u δ := by
  -- BEGIN PROOF
  obtain ⟨z, hz⟩ := closure_nonempty_iff.mp ⟨u, hc⟩
  have hn : ‖z‖ < 1 := by
    simpa [unitBall, mem_ball, dist_zero_right] using hi hz
  have hzu : z ≠ u := by
    intro he
    rw [he, hu] at hn
    exact (lt_irrefl _ hn)
  exact ⟨dist z u, dist_pos.mpr hzu, z, hz, fun hm => lt_irrefl _ (mem_ball.mp hm)⟩
  -- END PROOF

end LeanLibrary.RadialAccess
