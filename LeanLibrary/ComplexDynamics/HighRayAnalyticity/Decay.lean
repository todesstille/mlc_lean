module

public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Defs

public section

namespace LeanLibrary.HighRayAnalyticity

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

theorem approx_decay {v c : ℂ} {n : ℕ} (hc : c ∈ deepDomain v)
    (he : coreApprox (n+1) v c ^ 2 = coreApprox n (v^2) c - c*v^2)
    (hr : 3/4 ≤ (coreApprox (n+1) v c).re)
    (hb : ‖coreApprox n (v^2) c - coreValue (v^2) c‖ ≤ neighborBound n) :
    ‖coreApprox (n+1) v c - coreValue v c‖ ≤ neighborBound (n+1) := by
  -- BEGIN PROOF
  have hd : coreApprox (n+1) v c ^ 2 - coreValue v c ^ 2 =
      coreApprox n (v^2) c - coreValue (v^2) c := by
    rw [he, core_identity hc (core_step v c) (core_scale v c)]
    ring
  calc
    _ ≤ (2/3 : ℝ) * ‖coreApprox (n+1) v c ^ 2 - coreValue v c ^ 2‖ :=
      root_contraction hr (core_initial hc).1
    _ ≤ (2/3 : ℝ) * neighborBound n := by
      rw [hd]
      exact mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by rw [neighborBound, neighborBound, pow_succ]; ring
  -- END PROOF

end LeanLibrary.HighRayAnalyticity
