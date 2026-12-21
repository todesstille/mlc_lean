module

public import LeanLibrary.ComplexDynamics.PhaseSeparation.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

def parameterHeight (c : ℂ) := potential c c
def basinRadius (c : ℂ) := Real.exp (-potential c 0)
def scaledParameter (c : ℂ) := c * (basinRadius c : ℂ)^2
def highPoint (c : ℂ) (F : ℂ → ℂ) (z : ℂ) := F z / ((basinRadius c : ℂ)*z)

end LeanLibrary.ParameterHeight
