module

public import LeanLibrary.ComplexDynamics.GreenContinuity.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.ScaledDisk

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity

def radiusStep (c z : ℂ) := (basinRadius c : ℂ)*z^2
def targetHeight (c z : ℂ) := potential c 0 - Real.log ‖z‖
def aboveCritical (c : ℂ) := {w | potential c 0 < potential c w}
def scaledRadicand (c : ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  F (radiusStep c z) - scaledParameter c * z^2

end LeanLibrary.ScaledDisk
