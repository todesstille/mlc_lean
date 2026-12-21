module

public import LeanLibrary.ComplexDynamics.ParameterInfinity.Defs

public section

namespace LeanLibrary.ParameterInfinity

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
open LeanLibrary.CriticalProduct
open LeanLibrary.ParameterRoots
open LeanLibrary.ParameterAnalyticity

theorem normalization_error {c : ℂ} (hc : c ∈ escapingParameters) (hz : criticalCoord c ∈ seedDisk) :
    ‖c * parameterCoord c - 1‖ ≤ 8*‖criticalCoord c‖ := by
  -- BEGIN PROOF
  have h := basin_series c
  have he := high_close h.analytic (fun z hz => high_cauchy h.analytic h.bound hz) hz
  rw [h.normalized] at he
  rw [parameter_normalization hc]
  exact he
  -- END PROOF

end LeanLibrary.ParameterInfinity
