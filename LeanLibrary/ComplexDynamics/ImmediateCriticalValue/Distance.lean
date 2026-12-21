module

public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Defs

public section

namespace LeanLibrary.ImmediateCriticalValue

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback

theorem region_distance {A : Set ℂ} {M : ℝ} {a b : ℂ} (hb : ∀ z ∈ A, ‖z‖ ≤ M)
    (ha : a ∈ A) (hh : b ∈ A) : b ∈ closedBall a (2*M) := by
  -- BEGIN PROOF
  rw [Metric.mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le b a, hb a ha, hb b hh]
  -- END PROOF

end LeanLibrary.ImmediateCriticalValue
