module

public import LeanLibrary.ComplexDynamics.PeriodicParameterPair.Defs

public section

namespace LeanLibrary.PeriodicParameterPair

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
open LeanLibrary.PrimitiveDynamicAccess
open LeanLibrary.DynamicalRays LeanLibrary.RayExceptions LeanLibrary.PrimaryRayPeriod
open LeanLibrary.ParameterRays LeanLibrary.PeriodicParameterLanding LeanLibrary.RayBudget LeanLibrary.ParameterFibers

theorem companion_unique {S : Set ℂ} {u : ℂ} (hu : u ∈ S)
    (hp : ∃ v w, v ≠ w ∧ S = {v,w}) : ∃! v, v ∈ S ∧ v ≠ u := by
  -- BEGIN PROOF
  obtain ⟨v, w, hvw, rfl⟩ := hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
  rcases hu with rfl | rfl
  · exact ⟨w, ⟨Or.inr rfl, hvw.symm⟩, fun x hx => hx.1.resolve_left hx.2⟩
  · exact ⟨v, ⟨Or.inl rfl, hvw⟩, fun x hx => hx.1.resolve_right hx.2⟩
  -- END PROOF

end LeanLibrary.PeriodicParameterPair
