module

public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Defs

public section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

theorem continuous_quadratic {R : ℝ} {c : ℂ} {f : ℂ → ℂ} (hf : ContinuousOn f (halfDomain R)) :
    ContinuousOn (quadraticMap c ∘ f) (halfDomain R) := by
  -- BEGIN PROOF
  exact (continuous_quadraticMap c).comp_continuousOn hf
  -- END PROOF

end LeanLibrary.HalfPlanePullback
