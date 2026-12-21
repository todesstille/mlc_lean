module

public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Start
public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Step
public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Decay
public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Uniform
public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Limit
public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.Formula
public import LeanLibrary.ComplexDynamics.HighRayAnalyticity.High

public section
noncomputable section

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

variable {v c u : ℂ} {t : ℝ}

theorem approx_error (n : ℕ) (hc : c ∈ deepDomain v) :
    ‖coreApprox n v c - coreValue v c‖ ≤ neighborBound n := by
  induction n generalizing v with
  | zero => exact approx_start hc
  | succ n ih =>
    obtain ⟨he,hr⟩ := approx_step hc n
    exact approx_decay hc he hr (ih (deep_next hc))

theorem core_analytic (v : ℂ) : AnalyticOnNhd ℂ (coreValue v) (deepDomain v) :=
  core_holomorphic (core_uniform (fun n _ hc => approx_error n hc))

theorem deep_analytic (hc : c ∈ deepDomain (radiusPoint u t)) (hu : ‖u‖ = 1) (ht : 0 < t) :
    AnalyticAt ℂ (fun b => upperRay b u t) c :=
  deep_upper hc hu ht (core_analytic _) (fun b => upper_formula b)

end LeanLibrary.HighRayAnalyticity
