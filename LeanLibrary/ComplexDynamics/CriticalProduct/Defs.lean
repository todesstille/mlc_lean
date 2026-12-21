module

public import LeanLibrary.ComplexDynamics.ParameterContinuity.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.CriticalProduct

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
open LeanLibrary.CriticalCoordinate
open LeanLibrary.ParameterContinuity

def around (c : ℂ) : Filter (ℕ × ℂ) := atTop ×ˢ 𝓝 c
def criticalIter (n : ℕ) (c : ℂ) := (quadraticMap c)^[n] c
def orbitProduct (n : ℕ) (c : ℂ) := parameterCoord c ^ ((2 : ℕ)^n) * criticalIter n c
def iterCoord (n : ℕ) (c : ℂ) := highIter c n (criticalCoord c)

end LeanLibrary.CriticalProduct
