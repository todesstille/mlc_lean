module

public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Choose
public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Match
public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Equation
public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Thin
public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Successor
public import LeanLibrary.ComplexDynamics.RayFamilyDescent.Reach

public section
noncomputable section

namespace LeanLibrary.RayFamilyDescent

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

variable {U A : Set ℂ} {T a t : ℝ} {F : ℂ → ℂ × ℝ → ℂ}

theorem family_step (h : Patch U A T) (hf : RaysAbove U A a F) (ha : 0 ≤ a) :
    ∃ G, RaysAbove U A (a/2) G := by
  obtain ⟨G,hg⟩ := select_lifts h hf ha
  exact ⟨G,lifted_family h.system hg (lifts_agree hf hg ha)⟩

theorem dyadic_family (h : Patch U A T) (n : ℕ) :
    ∃ F, RaysAbove U A (T * thinLevel n) F := by
  induction n with
  | zero =>
    simp only [thinLevel,pow_zero,mul_one]
    exact ⟨initialRays,start_family h⟩
  | succ n ih =>
    obtain ⟨F,hf⟩ := ih
    rw [cutoff_succ]
    exact family_step h hf ((cutoff_data h.height.1).1 n).le

theorem arbitrarily_low (h : Patch U A T) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ a < t ∧ ∃ F, RaysAbove U A a F := by
  obtain ⟨hp,hl⟩ := cutoff_data h.height.1
  obtain ⟨n,hn⟩ := small_cutoff ht hl
  exact ⟨_,hp n,hn,dyadic_family h n⟩

end LeanLibrary.RayFamilyDescent
