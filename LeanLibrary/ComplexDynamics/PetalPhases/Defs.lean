module

public import LeanLibrary.ComplexDynamics.InteriorRooms.Result

@[expose] public section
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

def petalPhase (c : ℂ) (P : Set ℂ) (i : ℕ) := (quadraticMap c)^[i] '' P

def sampleConverges (c a : ℂ) (n : ℕ) (P : Set ℂ) : Prop :=
  ∀ z ∈ P, Tendsto (fun k : ℕ => (quadraticMap c)^[n*k] z) atTop (𝓝 a)

end LeanLibrary.PetalPhases
