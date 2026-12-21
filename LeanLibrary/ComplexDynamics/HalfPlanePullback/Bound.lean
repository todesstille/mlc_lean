module

public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Defs

public section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

theorem region_bound {c : ℂ} {A : Set ℂ} (h : WholeRegion c A) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ A, ‖x‖ ≤ M := by
  -- BEGIN PROOF
  exact ((filled_compact c).isBounded.subset (h.inside.trans interior_subset)).exists_pos_norm_le
  -- END PROOF

end LeanLibrary.HalfPlanePullback
