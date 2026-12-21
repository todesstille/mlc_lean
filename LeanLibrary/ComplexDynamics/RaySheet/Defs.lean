module

public import LeanLibrary.ComplexDynamics.HighRayLevels.Result

@[expose] public section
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

def angularSystem (A : Set ℂ) : Prop :=
  (∀ u ∈ A, ‖u‖ = 1) ∧ MapsTo (fun u : ℂ => u^2) A A

def avoidsRays (U A : Set ℂ) : Prop :=
  ∀ c ∈ U, ∀ u ∈ A, ∀ t : ℝ, 0 < t → parameterRay u t ≠ c

structure Patch (U A : Set ℂ) (T : ℝ) : Prop where
  domain : IsOpen U
  convex : Convex ℝ U
  inhabited : U.Nonempty
  system : angularSystem A
  clear : avoidsRays U A
  height : enoughHeight U T

structure Sheet (U : Set ℂ) (u : ℂ) (a : ℝ) (F : ℂ × ℝ → ℂ) : Prop where
  continuous : ContinuousOn F (U ×ˢ Ioi a)
  analytic : ∀ t : ℝ, a < t → AnalyticOnNhd ℂ (fun c => F (c,t)) U
  height : ∀ c ∈ U, ∀ t : ℝ, a < t → potential c (F (c,t)) = t
  nonzero : ∀ c ∈ U, ∀ t : ℝ, a < t → F (c,t) ≠ 0
  matchHigh : ∀ c ∈ U, ∀ t : ℝ, a < t → potential c 0 < t → F (c,t) = upperRay c u t

def RaysAbove (U A : Set ℂ) (a : ℝ) (F : ℂ → ℂ × ℝ → ℂ) : Prop :=
  (∀ u ∈ A, Sheet U u a (F u)) ∧ ∀ u ∈ A, ∀ c ∈ U, ∀ t : ℝ, a < t →
    quadraticMap c (F u (c,t)) = F (u^2) (c,2*t)

def initialRays (u : ℂ) (p : ℂ × ℝ) := upperRay p.1 u p.2

end LeanLibrary.RaySheet
