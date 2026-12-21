module

public import LeanLibrary.ComplexDynamics.LogarithmicRotation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CylinderProjection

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

def factor (a w : ℂ) := Complex.exp (-kappa * a * w)
def regularSet (a : ℂ) : Set ℂ := {w | factor a w ≠ 1}
def tau (a s w : ℂ) := s / (1 - factor a w)
def endScale (a w : ℂ) := Real.exp (2 * Real.pi * (a*w).im)
def punctures (s : ℂ) : Set ℂ := {z | z ≠ 0 ∧ z ≠ s}

end LeanLibrary.CylinderProjection
