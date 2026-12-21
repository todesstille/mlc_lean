module

public import LeanLibrary.ComplexDynamics.InteriorPeriods.Result
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
noncomputable section

namespace LeanLibrary.HyperbolicBoundary

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods

def unitTurn (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))

/-- All roots of unity of order strictly greater than one. -/
def rotations : Set ℂ := {l | ∃ k : ℕ, 1 < k ∧ IsPrimitiveRoot l k}

/-- Satellite attachment points from a given component. -/
def contacts (p : ℕ) (H : Set ℂ) : Set ℂ :=
  {c | c ∈ closure H ∧ ∃ q : ℕ, p < q ∧ ∃ K : Set ℂ, IsComponent q K ∧ c ∈ closure K}

end LeanLibrary.HyperbolicBoundary
