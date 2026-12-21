module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs
public import LeanLibrary.ComplexDynamics.QuadraticContact.Contact

/-!
# The exceptional multipliers of the quadratic family

The parameter is translated, t = c' − c. At a center we start the orbit
at the critical point. At multiplier one we can start at any cycle point.
Only simple poles are needed for the parameter derivative in both cases.
-/

@[expose] public section
noncomputable section

namespace LeanLibrary.PrimitiveParameter

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.QuadraticContact LeanLibrary.MultiplierRegularity

/-- Orbit data common to a marked parabolic point of multiplier one
and to a critical periodic point. The terminal index repeats the first. -/
structure Marking (c : ℂ) (p : ℕ) (z : ℕ → ℂ) : Prop where
  pos : 0 < p
  step : ∀ i < p, z (i+1) = quadraticMap c (z i)
  close : z p = z 0
  first : ∀ i < p, z i = z 0 → i = 0
  regular : ∀ i < p, i ≠ 0 → z i ≠ 0
  alternative : z 0 = 0 ∨ (∏ i ∈ Finset.range p, 2 * z i) = 1

/-- At the critical point the pushforward of a simple pole vanishes. -/
structure Weights (p : ℕ) (z u : ℕ → ℂ) : Prop where
  start : u 0 = 1
  terminal : u p = 1
  step : ∀ i < p, z i ≠ 0 → u i = 2 * z i * u (i+1)

def simpleForm (p : ℕ) (z u : ℕ → ℂ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range p, u i / (w - z i)

/-- The parameter derivative is taken with the dynamical point held fixed. -/
def response (c : ℂ) (p : ℕ) (a : ℂ) : ℂ :=
  deriv (fun t => family c p t a) 0

def movingMultiplier (c : ℂ) (p : ℕ) (w : ℂ × ℂ) : ℂ :=
  deriv (family c p w.1) w.2

/-- Local inverse of the multiplier on the marked period curve.
The final clause applies to every nearby periodic pair, so it also
implies uniqueness of the inverse as a germ. -/
structure Parametrizes (c a : ℂ) (p : ℕ) (L : ℂ) (g b : ℂ → ℂ) : Prop where
  param : AnalyticAt ℂ g L
  point : AnalyticAt ℂ b L
  base : g L = 0
  value : b L = a
  realizes : ∀ᶠ l in 𝓝 L, minimalPeriod (quadraticMap (c + g l)) (b l) = p ∧
    deriv (family c p (g l)) (b l) = l
  unique : ∀ᶠ w in 𝓝 ((0,a) : ℂ × ℂ), family c p w.1 w.2 = w.2 →
    g (movingMultiplier c p w) = w.1 ∧ b (movingMultiplier c p w) = w.2

end LeanLibrary.PrimitiveParameter
