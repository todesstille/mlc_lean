module

public import LeanLibrary.ComplexDynamics.HighRayLevels.Defs

public section

namespace LeanLibrary.HighRayLevels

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

theorem upper_identifies_parameter {c u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : potential c 0 < t)
    (he : upperRay c u t = c) : parameterRay u t = c := by
  -- BEGIN PROOF
  have hz := upper_input hu ht
  have ha : upperRay c u t ∈ aboveCritical c := high_maps (basin_series c) hz
  rw [he] at ha
  have hc : c ∈ escapingParameters := by
    intro hm
    have hh : potential c 0 < parameterHeight c := ha
    rw [connected_zero hm, (height_membership c).mpr hm] at hh
    exact (lt_irrefl 0) hh
  have hi := critical_unique hz he
  have hr : (basinRadius c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (basin_range c).1.ne'
  have hv : radiusPoint u t = parameterCoord c := by
    rw [parameterCoord, ← hi, rayInput, mul_div_cancel₀ _ hr]
  change mandelPoint (radiusPoint u t) = c
  rw [hv, mandel_left hc]
  -- END PROOF

end LeanLibrary.HighRayLevels
