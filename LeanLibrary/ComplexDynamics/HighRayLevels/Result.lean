module

public import LeanLibrary.ComplexDynamics.HighRayLevels.Uniform
public import LeanLibrary.ComplexDynamics.HighRayLevels.Margin
public import LeanLibrary.ComplexDynamics.HighRayLevels.Exact
public import LeanLibrary.ComplexDynamics.HighRayLevels.Finite
public import LeanLibrary.ComplexDynamics.HighRayLevels.Relation
public import LeanLibrary.ComplexDynamics.HighRayLevels.Identify
public import LeanLibrary.ComplexDynamics.HighRayLevels.Path

public section
noncomputable section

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

theorem starts_high {U : Set ℂ} {T t : ℝ} {c u : ℂ}
    (hT : enoughHeight U T) (hc : c ∈ U) (hu : ‖u‖ = 1) (ht : T < t) :
    potential c 0 < t ∧ AnalyticAt ℂ (fun d => upperRay d u t) c := by
  obtain ⟨hl,hd⟩ := deep_inputs hu ((hT.2 c hc).trans ht)
  exact ⟨hl,deep_analytic hd hu (hT.1.trans ht)⟩

end LeanLibrary.HighRayLevels
