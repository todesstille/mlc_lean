module

public import LeanLibrary.ComplexDynamics.ParameterRays.Defs

public section

namespace LeanLibrary.ParameterRays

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

theorem upper_input {c u : ℂ} {t : ℝ} (hu : ‖u‖ = 1) (ht : potential c 0 < t) :
    rayInput c u t ∈ puncturedBall := by
  -- BEGIN PROOF
  have hn : ‖rayInput c u t‖ = Real.exp (-t) / Real.exp (-potential c 0) := by
    rw [rayInput, radiusPoint, norm_div, norm_mul, hu, one_mul, basinRadius,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
  · rw [hn]
    exact (div_lt_one (Real.exp_pos _)).mpr (Real.exp_lt_exp.mpr (neg_lt_neg ht))
  · have hp : 0 < ‖rayInput c u t‖ := by
      rw [hn]
      exact div_pos (Real.exp_pos _) (Real.exp_pos _)
    exact fun hz => (norm_pos_iff.mp hp) (mem_singleton_iff.mp hz)
  -- END PROOF

end LeanLibrary.ParameterRays
