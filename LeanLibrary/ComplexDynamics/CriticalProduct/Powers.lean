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

theorem iter_decay {r : ℝ} (h : 0 < r) (k : r < 1) :
    Tendsto (fun n : ℕ => r^((2:ℕ)^n)) atTop (𝓝 0) := by
  -- BEGIN PROOF
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one h.le k).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1 : ℕ) < 2))
  -- END PROOF

end LeanLibrary.CriticalProduct
