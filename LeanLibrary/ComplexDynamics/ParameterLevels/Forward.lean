module

public import LeanLibrary.ComplexDynamics.ParameterLevels.Defs

public section

namespace LeanLibrary.ParameterLevels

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

theorem level_forward {t : ℝ} (hs : sphere (0:ℂ) (levelRadius t) ⊆ puncturedBall) :
    mandelPoint '' sphere (0:ℂ) (levelRadius t) ⊆ levelCurve t := by
  -- BEGIN PROOF
  rintro _ ⟨z, hz, rfl⟩
  change parameterHeight (mandelPoint z) = t
  have hn : ‖z‖ = levelRadius t := by
    simpa only [dist_zero_right] using mem_sphere.mp hz
  rw [mandel_height (hs hz), hn, levelRadius, Real.log_exp, neg_neg]
  -- END PROOF

end LeanLibrary.ParameterLevels
