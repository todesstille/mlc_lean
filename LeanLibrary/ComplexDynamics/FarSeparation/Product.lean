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

theorem small_product {c z w : ℂ} (hc : c ∈ farSet) (hz : firstBound c z) (hw : firstBound c w) :
    (basinRadius c * ‖z+w‖) * (basinRadius c * ‖z-w‖) < 1/4 := by
  -- BEGIN PROOF
  have hr := (basin_range c).1
  have hfar : basinRadius c < 1 / 128 := hc
  have hnorm : ‖z + w‖ * ‖z - w‖ = ‖quadraticMap c z - quadraticMap c w‖ := by
    rw [← norm_mul, quadraticMap_def, quadraticMap_def]
    congr 1
    ring
  have hb : basinRadius c * ‖quadraticMap c z - quadraticMap c w‖ ≤ 4 := by
    have h := mul_le_mul_of_nonneg_left (norm_sub_le (quadraticMap c z) (quadraticMap c w)) hr.le
    rw [mul_add] at h
    linarith [show basinRadius c * ‖quadraticMap c z‖ ≤ 2 from hz,
      show basinRadius c * ‖quadraticMap c w‖ ≤ 2 from hw]
  calc
    _ = basinRadius c * (basinRadius c * ‖quadraticMap c z - quadraticMap c w‖) := by
      rw [← hnorm]
      ring
    _ ≤ basinRadius c * 4 := mul_le_mul_of_nonneg_left hb hr.le
    _ < 1 / 4 := by linarith
  -- END PROOF

end LeanLibrary.FarSeparation
