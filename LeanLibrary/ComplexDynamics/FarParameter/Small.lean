module

public import LeanLibrary.ComplexDynamics.FarParameter.Defs

public section

namespace LeanLibrary.FarParameter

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
open LeanLibrary.ExteriorProperness
open LeanLibrary.ProperDiskMap
open LeanLibrary.BranchImages
open LeanLibrary.RegularDisk
open LeanLibrary.ProperFibers
open LeanLibrary.ConstantPortrait
open LeanLibrary.DiskDegreeOne
open LeanLibrary.ExternalCoordinate
open LeanLibrary.MandelbrotUniformization
open LeanLibrary.ParameterLevels
open LeanLibrary.DecreasingContinua
open LeanLibrary.MandelbrotConnected
open LeanLibrary.DynamicalRays LeanLibrary.FiniteClusterLimit LeanLibrary.BottcherUniqueness LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayExceptions LeanLibrary.FiniteExceptions LeanLibrary.ParabolicRoots LeanLibrary.PeriodicLanding
open LeanLibrary.ParameterRays
open LeanLibrary.UpperRayContinuity
open LeanLibrary.UpperRayBarrier
open LeanLibrary.ParabolicRayLimit
open LeanLibrary.RationalLanding LeanLibrary.PeriodicDirections
open LeanLibrary.PeriodicParameterLanding
open LeanLibrary.RightRoot
open LeanLibrary.DeepApproximation
open LeanLibrary.HighRayAnalyticity
open LeanLibrary.HighRayLevels
open LeanLibrary.RaySheet
open LeanLibrary.SheetRoot
open LeanLibrary.OrientedSheet
open LeanLibrary.SheetDescent
open LeanLibrary.RayFamilyDescent
open LeanLibrary.RayAgreement
open LeanLibrary.CompleteRays

theorem far_small_bound {c z : ℂ} (h : ¬ (2 ≤ ‖z‖ ∧ 2*‖c‖ ≤ ‖z‖^2)) :
    basinRadius c * ‖z‖ ≤ 2 := by
  -- BEGIN PROOF
  obtain ⟨hr, hr₁⟩ := basin_range c
  by_cases hz : 2 ≤ ‖z‖
  · have hc : ‖z‖ ^ 2 ≤ 2 * ‖c‖ := (lt_of_not_ge (fun hcz => h ⟨hz, hcz⟩)).le
    have hb := scaled_bound c
    rw [scaledParameter, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hb
    apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg z)) (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [mul_pow]
    have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg (basinRadius c))
    nlinarith only [hm, hb]
  · have hm := mul_le_mul_of_nonneg_right hr₁ (norm_nonneg z)
    rw [one_mul] at hm
    exact hm.trans (lt_of_not_ge hz).le
  -- END PROOF

end LeanLibrary.FarParameter
