module

public import LeanLibrary.ComplexDynamics.RadialBranch.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimitivePath

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.SatelliteTangency
open LeanLibrary.ParabolicRoots
open LeanLibrary.RadialBranch

def mirror (k j : ℂ → ℂ) (t : ℂ) := j (-k (radiusPath 1 t))

def RadialEntry (n q : ℕ) (c x : ℂ) : Prop :=
  ∃ P Z : ℂ → ℂ, MovingReturn n q c x P Z ∧ EntersLocus n P

end LeanLibrary.PrimitivePath
