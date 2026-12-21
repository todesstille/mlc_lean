module

public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Result

@[expose] public section
noncomputable section

namespace LeanLibrary.RayAgreement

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
open LeanLibrary.RaySheet
open LeanLibrary.SheetRoot
open LeanLibrary.OrientedSheet
open LeanLibrary.SheetDescent
open LeanLibrary.RayFamilyDescent

def CoincideAbove (A B : Set ℂ) (c : ℂ) (a b L : ℝ)
    (F G : ℂ → ℂ × ℝ → ℂ) : Prop :=
  ∀ u ∈ A, u ∈ B → ∀ t : ℝ, a < t → b < t → L < t → F u (c,t) = G u (c,t)

def RepresentsRay (c u : ℂ) (t : ℝ) (x : ℂ) : Prop :=
  ∃ (U A : Set ℂ) (a : ℝ) (F : ℂ → ℂ × ℝ → ℂ), angularSystem A ∧ RaysAbove U A a F ∧
    0 < a ∧ c ∈ U ∧ u ∈ A ∧ a < t ∧ F u (c,t) = x

def fullRay (c u : ℂ) (t : ℝ) : ℂ :=
  Classical.epsilon (RepresentsRay c u t)

end LeanLibrary.RayAgreement
