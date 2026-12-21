module

public import LeanLibrary.ComplexDynamics.MilnorUniformization.Result
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
noncomputable section

namespace LeanLibrary.RationalAttachments

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.HyperbolicComponents LeanLibrary.BoundaryExtension LeanLibrary.NeutralCycles
open LeanLibrary.ClosedComponents
open LeanLibrary.ComponentIntersections
open LeanLibrary.SatelliteAttachment LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter
open LeanLibrary.SatelliteTangency
open LeanLibrary.MilnorUniformization

def IsCyclePt (c : ℂ) (n : ℕ) (z : ℂ) : Prop :=
  0 < n ∧ IsPeriodicPt (quadraticMap c) n z ∧ minimalPeriod (quadraticMap c) z = n

def hyperbolicOfPeriod (n : ℕ) : Set ℂ :=
  {c | ∃ z, IsCyclePt c n z ∧ ‖Dynamics.periodicMultiplier (quadraticMap c) n z‖ < 1}

def IsHypComponent (n : ℕ) (H : Set ℂ) : Prop :=
  ∃ c ∈ hyperbolicOfPeriod n, H = connectedComponentIn (hyperbolicOfPeriod n) c

def rotation (θ : ℚ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))

def IsSatelliteRoot (n : ℕ) (H H' : Set ℂ) (θ : ℚ) (r : ℂ) : Prop :=
  r ∈ closure H ∩ closure H' ∧ ∃ z, IsCyclePt r n z ∧
    Dynamics.periodicMultiplier (quadraticMap r) n z = rotation θ

def Step (n d : ℕ) (H : Set ℂ) (θ : ℚ) (x : Set ℂ × ℂ) : Prop :=
  IsHypComponent (n*d) x.1 ∧ IsSatelliteRoot n H x.1 θ x.2

def UniqueStep : Prop :=
  ∀ (n d : ℕ), 0 < n → 2 ≤ d → ∀ H : Set ℂ, IsHypComponent n H →
    ∃! x, Step n d H (1 / (d : ℚ)) x

end LeanLibrary.RationalAttachments
