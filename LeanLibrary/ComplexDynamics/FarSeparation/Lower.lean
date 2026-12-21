module

public import LeanLibrary.ComplexDynamics.FarSeparation.Defs

public section

namespace LeanLibrary.FarSeparation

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

theorem first_lower {c z : ℂ} (hc : c ∈ farSet) (hz : firstBound c z) :
    1/2 ≤ basinRadius c * ‖z‖ := by
  -- BEGIN PROOF
  let R := basinRadius c
  have hr : 0 < R := (basin_range c).1
  have hs : R < 1 / 128 := hc
  have hp := far_lower hc
  rw [scaledParameter, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at hp
  have he : quadraticMap c z - z ^ 2 = c := by
    unfold quadraticMap
    ring
  have hq : ‖c‖ ≤ ‖quadraticMap c z‖ + ‖z‖ ^ 2 := by
    calc
      ‖c‖ = ‖quadraticMap c z - z ^ 2‖ := congrArg norm he.symm
      _ ≤ ‖quadraticMap c z‖ + ‖z‖ ^ 2 := by
        rw [← norm_pow]
        exact norm_sub_le (quadraticMap c z) (z ^ (2 : ℕ))
  change R * ‖quadraticMap c z‖ ≤ 2 at hz
  have hmul := mul_le_mul_of_nonneg_right hq (sq_nonneg R)
  have hbound := mul_le_mul_of_nonneg_left hz hr.le
  change (1 / 2 : ℝ) ≤ R * ‖z‖
  by_contra! h
  have hsq := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg z)) h.le 2
  change (1 / 2 : ℝ) ≤ ‖c‖ * R ^ 2 at hp
  nlinarith only [hp, hmul, hbound, hsq, hs]
  -- END PROOF

end LeanLibrary.FarSeparation
