module

public import LeanLibrary.ComplexDynamics.RadialSection.Defs

public section

namespace LeanLibrary.RadialSection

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
open LeanLibrary.SafeCaps

theorem caps_exclude_zero {E : ℂ → ℂ} {W : Set ℂ} {T : Set (ℂ × ℝ)} {r : ℝ}
    (hi : T ⊆ capFamily E W r) (hr : 0 < r) : (0 : ℂ) ∉ capUnion T := by
  -- BEGIN PROOF
  intro hz
  obtain ⟨p, hp, hball⟩ := Set.mem_iUnion₂.mp hz
  have hn : r < ‖(0 : ℂ)‖ := (hi hp).2.1 (ball_subset_closedBall hball)
  rw [norm_zero] at hn
  exact hr.not_gt hn
  -- END PROOF

end LeanLibrary.RadialSection
