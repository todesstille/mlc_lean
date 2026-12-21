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

theorem upper_joint {p : ℂ × ℝ} {u : ℂ} (hi : Continuous (fun q : ℂ × ℝ => rayInput q.1 u q.2))
    (hb : ∀ q : ℂ × ℂ, q.2 ∈ puncturedBall →
      ContinuousAt (fun w : ℂ × ℂ => highPoint w.1 (basinSeries w.1) w.2) q)
    (hu : ‖u‖ = 1) (ht : potential p.1 0 < p.2) :
    ContinuousAt (fun q : ℂ × ℝ => upperRay q.1 u q.2) p := by
  -- BEGIN PROOF
  have hc : Continuous (fun q : ℂ × ℝ => (q.1, rayInput q.1 u q.2)) :=
    continuous_fst.prodMk hi
  exact (hb (p.1, rayInput p.1 u p.2) (upper_input hu ht)).comp
    (f := fun q : ℂ × ℝ => (q.1, rayInput q.1 u q.2)) hc.continuousAt
  -- END PROOF

end LeanLibrary.UpperRayContinuity
