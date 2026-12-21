module

public import LeanLibrary.ComplexDynamics.PetalPullback.Defs

public section

namespace LeanLibrary.PetalPullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit

theorem chart_parameter {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n)
    {A : Set ℂ} (ha : C.petal ⊆ A) :
    DifferentiableOn ℂ C.ι (halfDomain C.R) ∧ MapsTo C.ι (halfDomain C.R) A := by
  -- BEGIN PROOF
  constructor
  · intro w hw
    exact (C.analytic w (C.radius.trans hw)).differentiableAt.differentiableWithinAt
  · intro w hw
    exact ha ⟨w, hw, rfl⟩
  -- END PROOF

end LeanLibrary.PetalPullback
