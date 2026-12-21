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

theorem phase_distinct {c a : ℂ} {n i j : ℕ} (hm : minimalPeriod (quadraticMap c) a = n)
    (hi : i < n) (hj : j < n) (he : i ≠ j) :
    (quadraticMap c)^[i] a ≠ (quadraticMap c)^[j] a := by
  -- BEGIN PROOF
  exact fun hp => he (phase_injective hm hi hj hp)
  -- END PROOF

end LeanLibrary.RoomPhaseRigidity
