module

public import LeanLibrary.ComplexDynamics.OutwardCaps.Defs

public section

namespace LeanLibrary.OutwardCaps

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

theorem shifted_band {v : ℂ} {r b : ℝ} (hv : 1 ≤ ‖v‖) (hb : b < 1-r) :
    capArc v b ⊆ outerBand r := by
  -- BEGIN PROOF
  intro z hz
  have hd := norm_sub_norm_le v z
  rw [← dist_eq_norm, dist_comm v z, mem_sphere.mp hz.2] at hd
  exact ⟨by linarith, mem_ball_zero_iff.mp hz.1⟩
  -- END PROOF

end LeanLibrary.OutwardCaps
