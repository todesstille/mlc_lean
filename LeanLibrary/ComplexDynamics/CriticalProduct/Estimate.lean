module

public import LeanLibrary.ComplexDynamics.CriticalProduct.Defs

public section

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

theorem iter_bound {c : ℂ} {r : ℝ} (hc : c ∈ escapingParameters) (hr : basinRadius c ≤ r) (n : ℕ) :
    ‖iterCoord n c‖ ≤ r^((2:ℕ)^n) := by
  -- BEGIN PROOF
  have he := step_bound c (critical_data hc).1.1 n
  rw [critical_radius hc] at he
  exact he.trans (pow_le_pow_left₀ (basin_range c).1.le hr _)
  -- END PROOF

end LeanLibrary.CriticalProduct
