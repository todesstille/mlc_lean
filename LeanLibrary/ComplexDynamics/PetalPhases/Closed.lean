module

public import LeanLibrary.ComplexDynamics.PetalPhases.Defs

public section

namespace LeanLibrary.PetalPhases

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

theorem phase_limit_boundary {c a : ℂ} {P : Set ℂ} {n : ℕ} (h : Patch c P) (hl : sampleConverges c a n P)
    (hi : MapsTo ((quadraticMap c)^[n]) P P) (hj : a ∈ juliaBoundary c) :
    a ∈ frontier (roomOf c P) := by
  -- BEGIN PROOF
  have hr := room_of_patch h
  obtain ⟨z, hz⟩ := h.connected.nonempty
  rw [hr.opened.frontier_eq]
  refine ⟨isClosed_closure.mem_of_tendsto (hl z hz) (Eventually.of_forall ?_), ?_⟩
  · intro k
    rw [iterate_mul]
    exact subset_closure ((seed_subset h).2 (hi.iterate k hz))
  · exact fun ha => (LeanLibrary.CutNesting.room_boundary_filled hr).2 a ha hj
  -- END PROOF

end LeanLibrary.PetalPhases
