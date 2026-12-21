module

public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Defs

public section

namespace LeanLibrary.RoomPhaseRigidity

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue
open LeanLibrary.InteriorRooms
open LeanLibrary.ClosedReturnMap LeanLibrary.ParabolicRoots LeanLibrary.PeriodicPointAccess
open LeanLibrary.PetalPhases
open LeanLibrary.PrimitiveAccessPair

theorem limits_equal {a b : ℂ} {U : Set ℂ} {F : ℂ → ℂ} (hu : U.Nonempty) (hf : ∀ z ∈ U, F z = a)
    (hg : ∀ z ∈ U, F z = b) : a = b := by
  -- BEGIN PROOF
  obtain ⟨z, hz⟩ := hu
  exact (hf z hz).symm.trans (hg z hz)
  -- END PROOF

end LeanLibrary.RoomPhaseRigidity
