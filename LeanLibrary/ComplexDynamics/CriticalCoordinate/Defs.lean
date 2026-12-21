module

public import LeanLibrary.ComplexDynamics.HighStability.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalCoordinate

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight
open LeanLibrary.GreenError
open LeanLibrary.GreenContinuity
open LeanLibrary.ScaledDisk
open LeanLibrary.BasinApproximants
open LeanLibrary.HighContraction
open LeanLibrary.ExteriorStability
open LeanLibrary.HighSeriesLimit
open LeanLibrary.ScaledIteration
open LeanLibrary.HighPotential
open LeanLibrary.HighInjectivity
open LeanLibrary.HighUniformization
open LeanLibrary.HighStability

def escapingParameters : Set ℂ := mandelbrotSetᶜ
def criticalCoord (c : ℂ) := invFunOn (highPoint c (basinSeries c)) puncturedBall c
def parameterCoord (c : ℂ) := (basinRadius c : ℂ) * criticalCoord c

end LeanLibrary.CriticalCoordinate
