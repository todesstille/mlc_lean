module

public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Translate
public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Step
public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Model
public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Pair
public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Back
public import LeanLibrary.ComplexDynamics.PrimitiveDynamicAccess.Instances

public section
noncomputable section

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

theorem primitive_dynamic_access {n : ℕ} (hn : 1 < n) : PrimitiveAccess n := by
  intro c x h hm
  letI : NeZero n := ⟨by omega⟩
  letI : Nontrivial (Fin n) := fin_has_two hn
  have hr := primitive_parabolic h hm
  have hu := unit_return_data h
  have hd := model_of_tails h hr hu
  obtain ⟨ν,ht⟩ := return_petals hu
  obtain ⟨u,⟨C⟩⟩ := return_chart ht
  obtain ⟨o,hc⟩ := critical_room_cycle C hn hm
  have hf := move_unit_time h o.val
  have hp := critical_two_access hc hd hr (phase_boundary C h o.val) hf
  have ha := access_moves hd hr hf (Nat.sub_le n o.val) hp
  rwa [phase_back h o] at ha

end LeanLibrary.PrimitiveDynamicAccess
