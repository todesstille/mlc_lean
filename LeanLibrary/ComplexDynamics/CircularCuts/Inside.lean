module

public import LeanLibrary.ComplexDynamics.CircularCuts.Defs

public section

namespace LeanLibrary.CircularCuts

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

theorem arc_band {u : ℂ} {r t : ℝ} (hu : ‖u‖ = 1) (ht : t < 1-r) :
    capArc u t ⊆ outerBand r := by
  -- BEGIN PROOF
  intro z hz
  have hh := dist_triangle_right u 0 z
  rw [dist_zero_right, hu, dist_comm u z, mem_sphere.mp hz.2, dist_comm 0 z, dist_zero_right] at hh
  exact ⟨show r < ‖z‖ by linarith, mem_ball_zero_iff.mp hz.1⟩
  -- END PROOF

end LeanLibrary.CircularCuts
