module

public import LeanLibrary.ComplexDynamics.PetalPhases.Result
public import TauCeti.Analysis.Complex.Conformal.Montel.Basic

@[expose] public section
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

def orbitFamily (c : ℂ) (n i : ℕ) := (quadraticMap c)^[n*i]

def RoomLimit (c : ℂ) (n : ℕ) (U : Set ℂ) (F : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ F U ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ z ∈ U, Tendsto (fun i => orbitFamily c n (φ i) z) atTop (𝓝 (F z))

end LeanLibrary.RoomPhaseRigidity
