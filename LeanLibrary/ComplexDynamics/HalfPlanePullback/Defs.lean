module

public import LeanLibrary.ComplexDynamics.ImmediateRegion.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.HalfPlanePullback

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion

def ThroughRegion (R : ℝ) (A : Set ℂ) (P f : ℂ → ℂ) : Prop :=
  ∃ H, DifferentiableOn ℂ H (halfDomain R) ∧ MapsTo H (halfDomain R) A ∧
    ∀ z ∈ halfDomain R, H (P z) = f z

end LeanLibrary.HalfPlanePullback
