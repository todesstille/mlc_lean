module

public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import LeanLibrary.ComplexDynamics.HyperbolicComponents.Uniformization

/-!
# Local parametrizations at the boundary of a hyperbolic component

A mark retains both the parameter and the limiting periodic point.
The sheet condition keeps track of which component approaches the mark.
The multiplier at a boundary point is always evaluated on a return.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.BoundaryExtension

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

def closedDisk : Set ℂ := closedBall 0 1

def sheet (p : ℕ) (b : ℂ) : Set (ℂ × ℂ) :=
  {w | w.1 ∈ region p b ∧ w ∈ marked p disk}

def traceSet (p : ℕ) (b : ℂ) : Set (ℂ × ℂ) :=
  (fun x => (x, mu p x)) '' region p b

/-- Conditions on a limiting mark for an approach from the specified component. -/
structure Landing (p : ℕ) (b c z l : ℂ) : Prop where
  edge : c ∈ frontier (region p b)
  mark : (c,z) ∈ closure (sheet p b)
  fixed : (quadraticMap c)^[p] z = z
  mult : value p (c,z) = l

/-- A candidate inverse sends nearby interior multipliers to actual cycles.
It recovers all nearby marked parameters of exact period p off c. -/
structure Branch (p : ℕ) (c z l : ℂ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ F l
  base : F l = c
  realizes : ∀ᶠ u in 𝓝 l, u ∈ disk → ∃ y, minimalPeriod (quadraticMap (F u)) y = p ∧
    value p (F u,y) = u
  captures : ∀ᶠ w in 𝓝 ((c,z) : ℂ × ℂ), w.1 ≠ c →
    minimalPeriod (quadraticMap w.1) w.2 = p → F (value p w) = w.1

def SatelliteMark (p : ℕ) (c z : ℂ) : Prop :=
  ∃ d q : ℕ, 0 < d ∧ 1 < q ∧ p = d*q ∧ minimalPeriod (quadraticMap c) z = d ∧
    IsPrimitiveRoot (value d (c,z)) q

/-- The order at the root distinguishes the primitive and satellite cases. -/
def Shape (p : ℕ) (c z l : ℂ) (F : ℂ → ℂ) : Prop :=
  (minimalPeriod (quadraticMap c) z = p ∧
    (l ≠ 1 → deriv F l ≠ 0) ∧
    (l = 1 → deriv F l = 0 ∧ deriv (deriv F) l ≠ 0)) ∨
  (l = 1 ∧ SatelliteMark p c z ∧ deriv F l ≠ 0)

/-- Holomorphic extension and boundary data. Injectivity on the circle
is a separate assertion. -/
structure Extends (p : ℕ) (b : ℂ) (F : ℂ → ℂ) : Prop where
  inside : Uniformizes p (region p b) F
  analytic : AnalyticOnNhd ℂ F closedDisk
  image : F '' closedDisk = closure (region p b)
  circle : F '' sphere 0 1 = frontier (region p b)
  boundary : ∀ l : ℂ, ‖l‖ = 1 → ∃ z, Landing p b (F l) z l ∧
    Branch p (F l) z l F ∧ Shape p (F l) z l F

end LeanLibrary.BoundaryExtension
