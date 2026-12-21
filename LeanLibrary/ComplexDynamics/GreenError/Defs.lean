module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

def logSize (z : ℂ) := Real.log (max 1 ‖z‖)
def logCost (c : ℂ) := Real.log (2+‖c‖)
def heightApprox (n : ℕ) (c z : ℂ) := ((2:ℝ)⁻¹)^n * logSize ((quadraticMap c)^[n] z)

end LeanLibrary.GreenError
