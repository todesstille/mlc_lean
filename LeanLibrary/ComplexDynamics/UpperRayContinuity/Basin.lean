module

public import LeanLibrary.ComplexDynamics.UpperRayContinuity.Defs

public section

namespace LeanLibrary.UpperRayContinuity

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

theorem basin_joint {p : ℂ × ℂ} (hp : p.2 ∈ puncturedBall) :
    ContinuousAt (fun q : ℂ × ℂ => highPoint q.1 (basinSeries q.1) q.2) p := by
  -- BEGIN PROOF
  have hr : Continuous (fun q : ℂ × ℂ => (basinRadius q.1 : ℂ)) :=
    (Complex.continuous_ofReal.comp continuous_basin_radius).comp continuous_fst
  have hn : (basinRadius p.1 : ℂ) * p.2 ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (basin_range p.1).1.ne') (mem_singleton_iff.not.mp hp.2)
  exact (basin_continuous p hp.1).div (hr.mul continuous_snd).continuousAt hn
  -- END PROOF

end LeanLibrary.UpperRayContinuity
