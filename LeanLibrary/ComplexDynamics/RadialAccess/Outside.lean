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

theorem radial_failure {E : ℂ → ℂ} {u x : ℂ} (h : ¬ RadialLimit E u x) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ t : ℝ in 𝓝[>] 0, ε ≤ dist (E (radialIn u t)) x := by
  -- BEGIN PROOF
  unfold RadialLimit at h
  rw [Metric.tendsto_nhds] at h
  push_neg at h
  obtain ⟨ε, hε, hf⟩ := h
  exact ⟨ε, hε, hf⟩
  -- END PROOF

end LeanLibrary.RadialAccess
