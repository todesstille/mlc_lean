module

public import LeanLibrary.ComplexDynamics.AngleItinerary.Defs

public section

namespace LeanLibrary.AngleItinerary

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
open LeanLibrary.FarParameter
open LeanLibrary.FarSeparation
open LeanLibrary.FarLanding
open LeanLibrary.FiniteRayCuts
open LeanLibrary.FreeComponents
open LeanLibrary.RayNormalFamily
open LeanLibrary.FreeLanding
open LeanLibrary.QuadraticRigidity LeanLibrary.MultiplierComparison LeanLibrary.AnalyticLanding
open LeanLibrary.FreePeriodicReturn
open LeanLibrary.FreeRepulsion
open LeanLibrary.FixedRayCycle
open LeanLibrary.FreePortrait
open LeanLibrary.HighRayError
open LeanLibrary.FarAsymptotic
open LeanLibrary.SlitEstimate
open LeanLibrary.FarTipLimit

theorem sum_grows {x y : ℝ → ℂ} {r : ℝ → ℝ} {a : ℂ} (ha : ‖a‖ = 1)
    (hx : Tendsto (fun H => (r H : ℂ)*x H) atTop (𝓝 a))
    (hy : Tendsto (fun H => (r H : ℂ)*y H) atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ H in atTop, 1 < ‖x H + y H‖ := by
  -- BEGIN PROOF
  have hn : ‖a + a‖ = 2 := by rw [← two_mul, norm_mul, Complex.norm_two, ha, mul_one]
  have hsum : Tendsto (fun H => ‖(r H : ℂ) * x H + (r H : ℂ) * y H‖) atTop (𝓝 2) := by
    rw [← hn]
    exact (hx.add hy).norm
  have habs : Tendsto (fun H => |r H|) atTop (𝓝 0) := by
    simpa only [norm_zero, Real.norm_eq_abs] using hr.norm
  have hlarge := hsum.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hsmall := habs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hlarge, hsmall] with H hL hS
  change 1 < ‖(r H : ℂ) * x H + (r H : ℂ) * y H‖ at hL
  change |r H| < 1 at hS
  rw [← mul_add, norm_mul, Complex.norm_real, Real.norm_eq_abs] at hL
  exact hL.trans_le (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hS.le (norm_nonneg (x H + y H)))
  -- END PROOF

end LeanLibrary.AngleItinerary
