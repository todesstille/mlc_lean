module

public import LeanLibrary.ComplexDynamics.QuadraticContact.Defs
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import Mathlib.FieldTheory.Separable

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadraticContact

open Complex Polynomial
open scoped Polynomial

/-- The outer indeterminate is the dynamical variable and the inner one is the parameter. -/
def universal : (ℂ[X])[X] := X ^ 2 + C X

def periodicEquation (n : ℕ) : (ℂ[X])[X] := universal.polyIterate n - X

def specialized (c : ℂ) (n : ℕ) : ℂ[X] := (quadraticPoly c).polyIterate n - X

def exceptional (n : ℕ) : ℂ[X] := (periodicEquation n).discr

end LeanLibrary.QuadraticContact
