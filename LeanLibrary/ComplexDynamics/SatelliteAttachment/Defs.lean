module

public import LeanLibrary.ComplexDynamics.ComponentIntersections.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteAttachment

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections

/-- A component is represented by its parameter set rather than a choice
of base point. The root is fixed in the definition. -/
def Rooted (p : ℕ) (c : ℂ) (S : Set ℂ) : Prop :=
  ∃ (b : ℂ) (G : ℂ → ℂ), b ∈ locus p ∧ S = region p b ∧ Extends p b G ∧ G 1 = c

def AtBoundary (p : ℕ) (c : ℂ) (S : Set ℂ) : Prop :=
  ∃ b ∈ locus p, S = region p b ∧ c ∈ frontier S

def Attached (p k : ℕ) (a l : ℂ) (S : Set ℂ) : Prop :=
  IsPrimitiveRoot l k ∧ 1 < k ∧ ∃ F, Extends p a F ∧ Rooted (p*k) (F l) S

end LeanLibrary.SatelliteAttachment
