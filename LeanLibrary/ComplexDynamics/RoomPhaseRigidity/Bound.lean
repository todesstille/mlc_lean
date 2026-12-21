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

theorem orbit_bound {c : ℂ} {U : Set ℂ} (h : Room c U) (n : ℕ) :
    TauCeti.IsLocallyBoundedOn (orbitFamily c n) U := by
  -- BEGIN PROOF
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (filled_compact c).isBounded
  rw [TauCeti.isLocallyBoundedOn_def]
  intro K hK _
  refine ⟨M, fun i z hz => ?_⟩
  exact hM _ ((filled_iter_iff c z (n * i)).mpr (h.inside (hK hz)))
  -- END PROOF

end LeanLibrary.RoomPhaseRigidity
