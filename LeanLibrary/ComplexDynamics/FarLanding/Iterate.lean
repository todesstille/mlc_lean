module

public import LeanLibrary.ComplexDynamics.FarLanding.Defs

public section

namespace LeanLibrary.FarLanding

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

theorem low_step {A : Set ℂ} {c u : ℂ} {s t : ℝ} {n : ℕ} (hs : angularSystem A)
    (hc : c ∈ freeParameters A) (hu : u ∈ A) (hd : c ∈ farSet)
    (ha : s ∈ lowTimes c) (hb : t ∈ lowTimes c)
    (hi : ‖fullRay c (u^2) (2*s) - fullRay c (u^2) (2*t)‖ ≤ thinLevel n * (4 / basinRadius c)) :
    ‖fullRay c u s - fullRay c u t‖ ≤ thinLevel (n+1) * (4 / basinRadius c) := by
  -- BEGIN PROOF
  have h := low_contraction hs hc hu hd ha hb
  rw [(full_data hs hc hu ha.1).2.2.2, (full_data hs hc hu hb.1).2.2.2] at h
  calc
    ‖fullRay c u s - fullRay c u t‖ ≤
        (1 / 2) * ‖fullRay c (u ^ 2) (2 * s) - fullRay c (u ^ 2) (2 * t)‖ := h
    _ ≤ (1 / 2) * (thinLevel n * (4 / basinRadius c)) :=
      mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = thinLevel (n + 1) * (4 / basinRadius c) := by
      simp only [thinLevel, pow_succ, one_div]
      ring
  -- END PROOF

end LeanLibrary.FarLanding
