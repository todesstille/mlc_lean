module

public import LeanLibrary.ComplexDynamics.DeepApproximation.Open
public import LeanLibrary.ComplexDynamics.DeepApproximation.Step
public import LeanLibrary.ComplexDynamics.DeepApproximation.Range
public import LeanLibrary.ComplexDynamics.DeepApproximation.Scale
public import LeanLibrary.ComplexDynamics.DeepApproximation.Bound
public import LeanLibrary.ComplexDynamics.DeepApproximation.Equation
public import LeanLibrary.ComplexDynamics.DeepApproximation.Start
public import LeanLibrary.ComplexDynamics.DeepApproximation.Analytic

public section
noncomputable section

namespace LeanLibrary.DeepApproximation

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

variable {v c : ℂ}

theorem deep_next (hc : c ∈ deepDomain v) : c ∈ deepDomain (v^2) :=
  deep_square hc (core_step v c)

theorem approx_data (n : ℕ) (hc : c ∈ deepDomain v) :
    AnalyticAt ℂ (coreApprox n v) c ∧ ‖coreApprox n v c - 1‖ ≤ 1/4 := by
  induction n generalizing v with
  | zero =>
    constructor
    · exact analyticAt_const
    · norm_num [coreApprox]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih (deep_next hc)
    have hs := radical_disk hb (core_perturbation hc (core_scale v c))
    exact ⟨core_analytic_step ha hs,(small_root hs).2.2⟩

end LeanLibrary.DeepApproximation
