module

public import LeanLibrary.ComplexDynamics.BoundaryExtension.Extension
public import LeanLibrary.ComplexDynamics.NeutralCycles.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ClosedComponents

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles

/-- A neutral return may have nonminimal period. -/
structure NeutralReturn (p : ℕ) (c z : ℂ) : Prop where
  pos : 0 < p
  fixed : (quadraticMap c)^[p] z = z
  unit : ‖value p (c,z)‖ = 1

def Realizes (p : ℕ) (c l : ℂ) : Prop :=
  ∃ z, minimalPeriod (quadraticMap c) z = p ∧ value p (c,z) = l

end LeanLibrary.ClosedComponents
