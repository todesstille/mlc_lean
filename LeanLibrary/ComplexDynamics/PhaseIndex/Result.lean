module

public import LeanLibrary.ComplexDynamics.PhaseIndex.Next
public import LeanLibrary.ComplexDynamics.PhaseIndex.Injective
public import LeanLibrary.ComplexDynamics.PhaseIndex.Iterate
public import LeanLibrary.ComplexDynamics.PhaseIndex.Reset
public import LeanLibrary.ComplexDynamics.PhaseIndex.Visit
public import LeanLibrary.ComplexDynamics.PhaseIndex.Distinct

public section
noncomputable section

namespace LeanLibrary.PhaseIndex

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
open Fin.NatCast

variable {n : ℕ} [NeZero n] {c a u : ℂ} {ν : ℕ}

theorem phase_family (C : Chart c a u ν n) (hn : 1 < n)
    (hm : minimalPeriod (quadraticMap c) a = n) : RoomFamily c (phases c C.petal n) := by
  have hp : 0 < n := by omega
  refine ⟨fun i => room_of_patch (phase_patch (petal_patch C hp) i.val),?_⟩
  exact fun i j he => phase_rooms_disjoint C hp hm i.isLt j.isLt (fun h => he (Fin.ext h))

theorem phases_forward (C : Chart c a u ν n) (hn : 1 < n) (i : Fin n) :
    MapsTo (quadraticMap c) (phases c C.petal n i) (phases c C.petal n (nextIndex i)) := by
  have hp := petal_patch C (show 0 < n by omega)
  apply patch_step (phase_patch hp i.val) (phase_patch hp (nextIndex i).val)
  rcases index_cases hn i with hi | ⟨hi,hj⟩
  · rw [hi]; exact petal_next _ _ _
  · rw [hj]; exact petal_wrap C hi

theorem cycle_from_origin (C : Chart c a u ν n) (hn : 1 < n)
    (hm : minimalPeriod (quadraticMap c) a = n) (o : Fin n) (ho : (0:ℂ) ∈ phases c C.petal n o) :
    RoomCycle c (phases c C.petal n) nextIndex o n :=
  ⟨phase_family C hn hm,hn,ho,phases_forward C hn,index_injective,
    fun i => index_reset i (index_iterate i n),fun i => index_visit o i (index_iterate o),
    index_distinct o (index_iterate o)⟩

end LeanLibrary.PhaseIndex
