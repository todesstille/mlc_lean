module

public import LeanLibrary.ComplexDynamics.RadialOscillation.Defs

public section

namespace LeanLibrary.RadialOscillation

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

theorem radial_disk {u : ℂ} {r t : ℝ} (hu : ‖u‖ = 1) (hr : 0 < r)
    (ht : 0 < t) (hs : 2*t < 1-r) : ball (radialIn u t) t ⊆ outerBand r := by
  -- BEGIN PROOF
  have hn := (radial_arc hu ht (by linarith : t < 1)).2
  intro z hz
  have hd := abs_norm_sub_norm_le z (radialIn u t)
  rw [← dist_eq_norm, hn] at hd
  obtain ⟨hl, hh⟩ := abs_lt.mp (hd.trans_lt (mem_ball.mp hz))
  exact ⟨by linarith, by linarith⟩
  -- END PROOF

end LeanLibrary.RadialOscillation
