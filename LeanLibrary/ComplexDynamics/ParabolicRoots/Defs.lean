module

public import LeanLibrary.ComplexDynamics.HyperbolicBoundary.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParabolicRoots

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization
open LeanLibrary.RationalAttachments LeanLibrary.InteriorPeriods
open LeanLibrary.HyperbolicBoundary

/-- Formal parabolic period. No assertion concerning external rays is
part of this definition. -/
def Parabolic (n : ℕ) (c : ℂ) : Prop :=
  ∃ (p k : ℕ) (z : ℂ), 0 < p ∧ 0 < k ∧ n = p*k ∧
    minimalPeriod (quadraticMap c) z = p ∧ IsPrimitiveRoot (value p (c,z)) k

def UnitTime (c z : ℂ) (m : ℕ) : Prop :=
  0 < m ∧ (quadraticMap c)^[m] z = z ∧ value m (c,z) = 1

def IsRoot (n : ℕ) (S : Set ℂ) (c : ℂ) : Prop :=
  IsComponent n S ∧ c ∈ frontier S ∧ Parabolic n c

end LeanLibrary.ParabolicRoots
