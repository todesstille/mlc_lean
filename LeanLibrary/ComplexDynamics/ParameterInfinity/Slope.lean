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

theorem slope_at_origin (he : ∀ᶠ w : ℂ in 𝓝[≠] 0, w⁻¹ ∈ escapingParameters)
    (ht : Tendsto (fun w : ℂ => criticalCoord w⁻¹) (𝓝[≠] 0) (𝓝 0))
    (hb : ∀ c ∈ escapingParameters, criticalCoord c ∈ seedDisk →
      ‖c * parameterCoord c - 1‖ ≤ 8*‖criticalCoord c‖) :
    HasDerivAt exteriorCoord 1 0 := by
  -- BEGIN PROOF
  have hs : ∀ᶠ w : ℂ in 𝓝[≠] 0, criticalCoord w⁻¹ ∈ seedDisk :=
    ht (ball_mem_nhds _ (by norm_num))
  have hbound : ∀ᶠ w : ℂ in 𝓝[≠] 0,
      ‖w⁻¹ * parameterCoord w⁻¹ - 1‖ ≤ 8 * ‖criticalCoord w⁻¹‖ :=
    (he.and hs).mono fun w hw => hb w⁻¹ hw.1 hw.2
  have hn : Tendsto (fun w : ℂ => 8 * ‖criticalCoord w⁻¹‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      (tendsto_const_nhds (x := (8 : ℝ))).mul ht.norm
  have hlim := squeeze_zero_norm' hbound hn
  have hprod : Tendsto (fun w : ℂ => w⁻¹ * parameterCoord w⁻¹) (𝓝[≠] 0) (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hlim.add (tendsto_const_nhds (x := (1 : ℂ)))
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hne : ∀ᶠ w : ℂ in 𝓝[≠] 0, w ≠ 0 := self_mem_nhdsWithin
  exact hprod.congr' (hne.mono fun w hw => by simp [slope_def_module, exteriorCoord, hw, smul_eq_mul])
  -- END PROOF

end LeanLibrary.ParameterInfinity
