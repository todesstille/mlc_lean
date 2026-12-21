module

public import LeanLibrary.ComplexDynamics.FreeRepulsion.Defs

public section

namespace LeanLibrary.FreeRepulsion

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

theorem far_julia_large {c x : ℂ} (hd : c ∈ farSet) (hj : x ∈ Dynamics.juliaSet (quadraticMap c)) :
    1 < ‖x‖ := by
  -- BEGIN PROOF
  have hdeg : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  have hj' := Polynomial.juliaSet_eval_eq_frontier_filledJuliaSet hdeg
  rw [eval_quadraticPoly_eq_quadraticMap] at hj'
  rw [hj'] at hj
  have hx : x ∈ (quadraticPoly c).filledJuliaSet :=
    (Polynomial.isClosed_filledJuliaSet hdeg).closure_subset (frontier_subset_closure hj)
  have hzero : potential c x = 0 := (Polynomial.dynamicalGreen_eq_zero_iff hdeg).mpr hx
  have hstep : potential c (quadraticMap c x) = 0 := by
    simpa only [Function.iterate_one, hzero, mul_zero] using quadratic_height c x 1
  have hb : firstBound c x := below_bound (by rw [hstep]; exact (far_escaping hd).2.1.le)
  have hlo := first_lower hd hb
  have hr : basinRadius c < 1 / 128 := hd
  by_contra hn
  have hle := mul_le_mul_of_nonneg_left (le_of_not_gt hn) (basin_range c).1.le
  linarith
  -- END PROOF

end LeanLibrary.FreeRepulsion
