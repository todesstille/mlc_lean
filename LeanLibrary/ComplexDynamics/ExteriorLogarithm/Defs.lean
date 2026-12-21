module

public import LeanLibrary.ComplexDynamics.DirectMotion.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorLogarithm

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion

def filled (c : ℂ) : Set ℂ := (quadraticPoly c).filledJuliaSet
def juliaBoundary (c : ℂ) : Set ℂ := frontier (filled c)

def numerator (g : ℂ → ℂ) (x z : ℂ) := g z - x*z
def diskLog (g : ℂ → ℂ) (x : ℂ) (B : ℂ → ℂ) : Prop :=
  ContinuousOn B unitBall ∧ ∀ z ∈ puncturedBall,
    Complex.exp (B z) = (externalPoint g z - x)*z

end LeanLibrary.ExteriorLogarithm
