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

theorem inverted_bound {w : ℂ} (hw : w⁻¹ ∈ escapingParameters) :
    ‖criticalCoord w⁻¹‖ ≤ Real.sqrt (2*‖w‖) := by
  -- BEGIN PROOF
  have hn : w ≠ 0 := by
    rintro rfl
    exact hw (by simpa only [inv_zero] using zero_mem_mandelbrotSet)
  have he := scaled_bound w⁻¹
  rw [scaledParameter, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (basin_range w⁻¹).1, inv_mul_eq_div] at he
  rw [critical_radius hw]
  exact Real.le_sqrt_of_sq_le ((div_le_iff₀ (norm_pos_iff.mpr hn)).mp he)
  -- END PROOF

end LeanLibrary.ParameterInfinity
