module

public import LeanLibrary.ComplexDynamics.CriticalRoomCycle.Union
public import LeanLibrary.ComplexDynamics.CriticalRoomCycle.Start
public import LeanLibrary.ComplexDynamics.CriticalRoomCycle.Lift
public import LeanLibrary.ComplexDynamics.CriticalRoomCycle.Previous
public import LeanLibrary.ComplexDynamics.CriticalRoomCycle.Phase

public section
noncomputable section

namespace LeanLibrary.CriticalRoomCycle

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

theorem critical_room_cycle {n : ℕ} [NeZero n] {c a u : ℂ} {ν : ℕ}
    (C : Chart c a u ν n) (hn : 1 < n) (hm : minimalPeriod (quadraticMap c) a = n) :
    ∃ o : Fin n, RoomCycle c (phases c C.petal n) nextIndex o n := by
  have ha := phase_family C hn hm
  have hf := phases_forward C hn
  have hp : 0 < n := by omega
  have hc := immediate_critical_value C hp (region_union ha hf) (union_petal C hp)
  obtain ⟨o,ho⟩ := find_critical ha hf hc phase_previous
    (fun i hv h => critical_preimage (ha.room i) (ha.room _) hv h)
  exact ⟨o,cycle_from_origin C hn hm o ho⟩

end LeanLibrary.CriticalRoomCycle
