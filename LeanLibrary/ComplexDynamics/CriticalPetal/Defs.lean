module

public import LeanLibrary.ComplexDynamics.SchlichtReciprocal.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalPetal

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.SchlichtReciprocal

/-- Scaled output of the cubic model at the disk parametrization. -/
def output (z : ℂ) : ℂ := z * (1-z/2)^4 / (1+z/2)^6

def residual (z : ℂ) : ℂ := 20 - 15*z + 6*z^2 - 3/4*z^3

def remainder (z : ℂ) : ℂ := z^2 * residual z / (1-z/2)^4

def height (w : ℂ) : ℝ := ((-w/2)⁻¹).re

def petal : Set ℂ := {w | 27/2 ≤ height w}

end LeanLibrary.CriticalPetal
