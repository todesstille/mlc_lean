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

theorem lens_connected {a y : ℂ} (hd : 0 < dist y a) (n : ℕ) :
    IsConnected (approachLens a y n) := by
  -- BEGIN PROOF
  have hy : y ∈ closure (ball a (dist y a)) := by
    rw [closure_ball a hd.ne']
    exact mem_closedBall.mpr le_rfl
  change IsConnected (ball a (dist y a) ∩ ball y (1 / ((n : ℝ) + 1)))
  apply ((convex_ball _ _).inter (convex_ball _ _)).isConnected
  obtain ⟨z, hz, hzy⟩ := Metric.mem_closure_iff.mp hy (1 / ((n : ℝ) + 1)) (by positivity)
  exact ⟨z, hz, mem_ball.mpr (by simpa only [dist_comm z y] using hzy)⟩
  -- END PROOF

end LeanLibrary.DenseLanding
