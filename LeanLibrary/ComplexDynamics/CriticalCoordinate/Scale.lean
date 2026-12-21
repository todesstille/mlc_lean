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

theorem parameter_norm {c : ℂ} (he : ‖criticalCoord c‖ = basinRadius c) :
    ‖parameterCoord c‖ = basinRadius c ^ 2 := by
  -- BEGIN PROOF
  rw [parameterCoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (basin_range c).1.le, he, pow_two]
  -- END PROOF

end LeanLibrary.CriticalCoordinate
