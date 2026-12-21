module

public import LeanLibrary.ComplexDynamics.HalfPlanePullback.Defs

public section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

theorem shift_equation {R : ℝ} {c : ℂ} {P f G : ℂ → ℂ} {m : ℕ}
    (he : ∀ z ∈ halfDomain R, G (P z) = (quadraticMap c)^[m+1] (f z)) :
    ∀ z ∈ halfDomain R, G (P z) = (quadraticMap c)^[m] ((quadraticMap c ∘ f) z) := by
  -- BEGIN PROOF
  intro z hz
  exact (he z hz).trans (Function.iterate_succ_apply _ _ _)
  -- END PROOF

end LeanLibrary.HalfPlanePullback
