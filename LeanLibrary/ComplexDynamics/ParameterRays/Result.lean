module

public import LeanLibrary.ComplexDynamics.ParameterRays.Height
public import LeanLibrary.ComplexDynamics.ParameterRays.Coordinate
public import LeanLibrary.ComplexDynamics.ParameterRays.Input
public import LeanLibrary.ComplexDynamics.ParameterRays.Iteration
public import LeanLibrary.ComplexDynamics.ParameterRays.Critical
public import LeanLibrary.ComplexDynamics.ParameterRays.Match
public import LeanLibrary.ComplexDynamics.ParameterRays.Parameter
public import LeanLibrary.ComplexDynamics.ParameterRays.Compact

public section
noncomputable section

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

variable {u c : ℂ} {t : ℝ}

theorem upper_iterate (hu : ‖u‖ = 1) (ht : potential c 0 < t) (n : ℕ) :
    (quadraticMap c)^[n] (upperRay c u t) = upperRay c (squareIter n u) (2^n*t) := by
  unfold upperRay
  rw [high_iterate (basin_series c) (upper_input hu ht) n, input_power]

theorem critical_on_ray (hu : ‖u‖ = 1) (ht : 0 < t) :
    potential (parameterRay u t) 0 < t ∧
    upperRay (parameterRay u t) u t = parameterRay u t := by
  obtain ⟨hc,he⟩ := parameter_ray_coord hu ht
  exact ⟨by linarith [(critical_height (parameterRay u t)).1,parameter_ray_height hu ht],
    upper_critical hc he⟩

end LeanLibrary.ParameterRays
