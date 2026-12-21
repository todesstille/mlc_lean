module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.TwistedDomains

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

def stretch : ℝ := Real.exp (Real.pi * Real.sqrt 2)
def strip : Set ℂ := {a | |a.im| ≤ Real.sqrt 2 / 2}
def twistedDomain (φ : ℂ → ℂ) (l : ℂ) := (fun z => l*z) ⁻¹' (φ '' domainV)
def cp (φ : ℂ → ℂ) (l : ℂ) := criticalPoint φ / l
def quadPoint (l : ℂ) : ℂ := (-8/27) / l

end LeanLibrary.TwistedDomains
