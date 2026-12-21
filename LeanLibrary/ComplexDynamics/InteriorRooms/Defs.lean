module

public import LeanLibrary.ComplexDynamics.ImmediateCriticalValue.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.InteriorRooms

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion
open LeanLibrary.ImmediateRegion
open LeanLibrary.HalfPlanePullback
open LeanLibrary.QuadraticContact LeanLibrary.ParabolicCriticalOrbit
open LeanLibrary.PetalPullback
open LeanLibrary.ImmediateCriticalValue

def roomOf (c : ℂ) (P : Set ℂ) := connectedComponentIn (interior (filled c)) (Classical.epsilon (· ∈ P))

structure Patch (c : ℂ) (P : Set ℂ) : Prop where
  opened : IsOpen P
  connected : IsConnected P
  inside : P ⊆ interior (filled c)

end LeanLibrary.InteriorRooms
