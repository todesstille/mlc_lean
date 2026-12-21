module

public import LeanLibrary.ComplexDynamics.RootAccess.Result
public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Schwarz
public import LeanLibrary.ComplexDynamics.QuadraticContact.Contact

@[expose] public section
noncomputable section

namespace LeanLibrary.ImmediateRegion

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.ExteriorLogarithm LeanLibrary.TrappedReturn LeanLibrary.QuadraticPreimage
open LeanLibrary.RoomSeparation LeanLibrary.CriticalSymmetry LeanLibrary.JuliaExpansion

structure WholeRegion (c : ℂ) (A : Set ℂ) : Prop where
  inside : A ⊆ interior (filled c)
  forward : MapsTo (quadraticMap c) A A
  maximal : ∀ S : Set ℂ, IsPreconnected S → S ⊆ interior (filled c) → (S ∩ A).Nonempty → S ⊆ A

def halfDomain (R : ℝ) : Set ℂ := {w | R < w.re}

end LeanLibrary.ImmediateRegion
