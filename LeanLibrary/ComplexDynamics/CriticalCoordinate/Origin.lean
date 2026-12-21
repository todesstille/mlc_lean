module

public import LeanLibrary.ComplexDynamics.CriticalCoordinate.Defs

public section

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

theorem parameter_product {c : ℂ} (hz : criticalCoord c ∈ puncturedBall)
    (he : highPoint c (basinSeries c) (criticalCoord c) = c) :
    c * parameterCoord c = basinSeries c (criticalCoord c) := by
  -- BEGIN PROOF
  have hr : (basinRadius c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  have hn : criticalCoord c ≠ 0 := Set.mem_singleton_iff.not.mp hz.2
  exact ((div_eq_iff (mul_ne_zero hr hn)).mp he).symm
  -- END PROOF

end LeanLibrary.CriticalCoordinate
