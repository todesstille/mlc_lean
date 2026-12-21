module

public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Defs

public section

namespace LeanLibrary.PrimitiveDynamicAccess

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
open LeanLibrary.RoomPhaseRigidity
open LeanLibrary.FiniteRoomTree LeanLibrary.ProjectionOrbit
open LeanLibrary.PhaseIndex
open LeanLibrary.CriticalRoomCycle
open LeanLibrary.ParabolicAccessPeriod LeanLibrary.PrimitiveAccessPair LeanLibrary.ParabolicTails
open LeanLibrary.CanonicalRays LeanLibrary.BoundaryParametrization LeanLibrary.FullPrimaryPortrait
open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.RootAccess LeanLibrary.RoomReturnOrder

theorem access_moves {n k : ℕ} {c x : ℂ} (h : RayModel c (seriesAt c)) (hr : Parabolic n c)
    (hf : UnitTime c x n) (hk : k ≤ n) (ha : TwoAccess c x) :
    TwoAccess c ((quadraticMap c)^[k] x) := by
  -- BEGIN PROOF
  obtain ⟨u, v, hu, hv, hn⟩ := ha
  have hp := (parabolic_all_angles hr hf).2.2.2
  exact ⟨squareIter k u, squareIter k v, point_iterate h k hu, point_iterate h k hv,
    fun he => hn (power_injective hk (hp u hu).1 (hp v hv).1 (fun w => power_add w (n - k) k) he)⟩
  -- END PROOF

end LeanLibrary.PrimitiveDynamicAccess
