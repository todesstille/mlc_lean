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

theorem neighbor_fixed {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) :
    ∃ w ∈ halfDomain C.R, C.F w ∈ halfDomain C.R := by
  -- BEGIN PROOF
  obtain ⟨w, hw⟩ := (domain_data C.R).2.1.nonempty
  exact ⟨w, hw, C.coord.mapsTo hw⟩
  -- END PROOF

end LeanLibrary.ImmediateCriticalValue
