module

public import LeanLibrary.ComplexDynamics.ExteriorProperness.Defs

public section

namespace LeanLibrary.ExteriorProperness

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
open LeanLibrary.ParameterInfinity

theorem radius_continuous (he : ∀ w ∈ exteriorDomain, ‖exteriorCoord w‖ = extendedRadius w) :
    Continuous extendedRadius := by
  -- BEGIN PROOF
  refine continuous_iff_continuousAt.mpr fun w => ?_
  by_cases hn : w = 0
  · subst w
    have hz : (0 : ℂ) ∈ exteriorDomain := Or.inl rfl
    exact (exterior_analytic 0 hz).continuousAt.norm.congr ((exterior_open.eventually_mem hz).mono he)
  · have hc : ContinuousAt (fun z : ℂ => Real.exp (-parameterHeight z⁻¹)) w :=
      Real.continuous_exp.continuousAt.comp
        (continuous_parameter_height.continuousAt.comp (continuousAt_inv₀ hn)).neg
    exact hc.congr ((eventually_ne_nhds hn).mono fun _ hz => by
      rw [extendedRadius, ite_eq_right hz])
  -- END PROOF

end LeanLibrary.ExteriorProperness
