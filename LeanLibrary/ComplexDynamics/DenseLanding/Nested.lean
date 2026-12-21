module

public import LeanLibrary.ComplexDynamics.DenseLanding.Defs

public section

namespace LeanLibrary.DenseLanding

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

theorem lens_antitone (a y : ℂ) : Antitone (approachLens a y) := by
  -- BEGIN PROOF
  intro m n hmn
  have hr : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast hmn : (m : ℝ) ≤ (n : ℝ)) 1
  intro z hz
  exact ⟨hz.1, ball_subset_ball hr hz.2⟩
  -- END PROOF

end LeanLibrary.DenseLanding
