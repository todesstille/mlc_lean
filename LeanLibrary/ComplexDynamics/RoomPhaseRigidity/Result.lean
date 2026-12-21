module

public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Bound
public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Select
public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Identity
public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Compare
public import LeanLibrary.ComplexDynamics.RoomPhaseRigidity.Different

public section
noncomputable section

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

variable {c a b : ℂ} {n : ℕ} {P Q : Set ℂ}

theorem same_room_limit (hp : Patch c P) (hq : Patch c Q) (h1 : sampleConverges c a n P)
    (h2 : sampleConverges c b n Q) (he : roomOf c P = roomOf c Q) : a = b := by
  have hr := room_of_patch hp
  obtain ⟨F,hF⟩ := select_room_limit hr.opened (orbit_bound hr n)
  have hi : Q ⊆ roomOf c P := by rw [he]; exact (seed_subset hq).2
  exact limits_equal hr.connected.nonempty (limit_identity hr hp (seed_subset hp).2 hF h1)
    (limit_identity hr hq hi hF h2)

theorem phase_rooms_disjoint {u : ℂ} {ν i j : ℕ} (C : Chart c a u ν n)
    (hn : 0 < n) (hm : minimalPeriod (quadraticMap c) a = n)
    (hi : i < n) (hj : j < n) (he : i ≠ j) :
    Disjoint (roomOf c (petalPhase c C.petal i)) (roomOf c (petalPhase c C.petal j)) := by
  have hp := petal_patch C hn
  have hl : sampleConverges c a n C.petal := chart_converges C
  apply room_separate (room_of_patch (phase_patch hp i)) (room_of_patch (phase_patch hp j))
  exact fun h => phase_distinct hm hi hj he (same_room_limit (phase_patch hp i) (phase_patch hp j)
    (phase_convergence hl i) (phase_convergence hl j) h)

end LeanLibrary.RoomPhaseRigidity
