module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import LeanLibrary.ComplexDynamics.QuantitativeInverse.Result
public import PaperLib.Dynamics.Complex.MandelbrotSet

@[expose] public section
noncomputable section

namespace LeanLibrary.DiskRadical

open Complex Function Filter Metric Set Topology
open scoped Topology

def unitBall : Set ℂ := ball 0 1
def puncturedBall : Set ℂ := unitBall \ {0}
def realStart (z : ℂ) : Prop := z.im = 0 ∧ 1 ≤ z.re

end LeanLibrary.DiskRadical
