module

public import LeanLibrary.ComplexDynamics.PetalPhases.Initial
public import LeanLibrary.ComplexDynamics.PetalPhases.Patch
public import LeanLibrary.ComplexDynamics.PetalPhases.Limit
public import LeanLibrary.ComplexDynamics.PetalPhases.Next
public import LeanLibrary.ComplexDynamics.PetalPhases.Reset
public import LeanLibrary.ComplexDynamics.PetalPhases.Closed
public import LeanLibrary.ComplexDynamics.PetalPhases.Returns

public section
noncomputable section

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

theorem phase_boundary {c a u : ℂ} {ν n : ℕ} (C : Chart c a u ν n) (h : UnitTime c a n)
    (i : ℕ) : (quadraticMap c)^[i] a ∈ frontier (roomOf c (petalPhase c C.petal i)) :=
  phase_limit_boundary (phase_patch (petal_patch C h.1) i)
    (phase_convergence (show sampleConverges c a n C.petal from chart_converges C) i)
    (phase_returns (petal_returns C) i)
    (boundary_iterate (boundary_julia c) i (unit_point_boundary h))

end LeanLibrary.PetalPhases
