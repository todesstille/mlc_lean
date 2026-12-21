module

public import LeanLibrary.ComplexDynamics.RaySheet.Margin
public import LeanLibrary.ComplexDynamics.RaySheet.Start
public import LeanLibrary.ComplexDynamics.RaySheet.Step
public import LeanLibrary.ComplexDynamics.RaySheet.Critical
public import LeanLibrary.ComplexDynamics.RaySheet.NoValue
public import LeanLibrary.ComplexDynamics.RaySheet.Interval

public section
noncomputable section

namespace LeanLibrary.RaySheet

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

variable {U A : Set ℂ} {T a : ℝ} {u : ℂ} {F : ℂ × ℝ → ℂ}

theorem start_family (h : Patch U A T) : RaysAbove U A T initialRays :=
  ⟨fun _ hu => initial_sheet h hu (initial_margin h),
   fun _ hu _ hc _ ht => initial_step h hu hc ht⟩

theorem misses_value (h : Patch U A T) (hu : u ∈ A) (hf : Sheet U u a F) (ha : 0 ≤ a) :
    ∀ c ∈ U, ∀ t : ℝ, a < t → F (c,t) ≠ c :=
  sheet_no_value h hu hf ha (fun _ _ ht he => critical_time ht he)

end LeanLibrary.RaySheet
