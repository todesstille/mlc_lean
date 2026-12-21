module

public import LeanLibrary.ComplexDynamics.HighInjectivity.Defs

public section

namespace LeanLibrary.HighInjectivity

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

theorem high_odd {c z : ℂ} {g : ℂ → ℂ} (he : ∀ z ∈ unitBall, g (-z) = g z) (hz : z ∈ puncturedBall) :
    highPoint c g (-z) = -highPoint c g z := by
  -- BEGIN PROOF
  rw [highPoint, highPoint, he z hz.1, mul_neg, div_neg]
  -- END PROOF

end LeanLibrary.HighInjectivity
