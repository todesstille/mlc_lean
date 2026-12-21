module

public import LeanLibrary.ComplexDynamics.CompleteRays.Patch
public import LeanLibrary.ComplexDynamics.CompleteRays.Analytic
public import LeanLibrary.ComplexDynamics.CompleteRays.Time
public import LeanLibrary.ComplexDynamics.CompleteRays.Value
public import LeanLibrary.ComplexDynamics.CompleteRays.Dynamics

public section
noncomputable section

namespace LeanLibrary.CompleteRays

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
open LeanLibrary.RayAgreement

variable {A : Set ℂ} {u c : ℂ} {t : ℝ}

theorem finite_patch (hs : angularSystem A) (hc : c ∈ freeParameters A) (ht : 0 < t) :
    ∃ (U : Set ℂ) (a : ℝ) (F : ℂ → ℂ × ℝ → ℂ),
      IsOpen U ∧ c ∈ U ∧ 0 < a ∧ a < t ∧ RaysAbove U A a F := by
  obtain ⟨U,T,h,hm⟩ := free_patch hs hc
  obtain ⟨a,ha,hl,F,hf⟩ := arbitrarily_low h ht
  exact ⟨U,a,F,h.domain,hm,ha,hl,hf⟩

theorem full_analytic (hs : angularSystem A) (hu : u ∈ A) (ht : 0 < t) :
    AnalyticOnNhd ℂ (fun d => fullRay d u t) (freeParameters A) := by
  intro c hc
  obtain ⟨U,a,F,ho,hm,ha,hl,hf⟩ := finite_patch hs hc ht
  exact local_analytic ho hs hf ha hm hu hl

theorem full_continuous (hs : angularSystem A) (hc : c ∈ freeParameters A) (hu : u ∈ A) :
    ContinuousOn (fullRay c u) (Ioi 0) := by
  intro t ht
  obtain ⟨U,a,F,_,hm,ha,hl,hf⟩ := finite_patch hs hc ht
  exact (local_time hs hf ha hm hu hl).continuousWithinAt

theorem full_data (hs : angularSystem A) (hc : c ∈ freeParameters A)
    (hu : u ∈ A) (ht : 0 < t) :
    potential c (fullRay c u t) = t ∧ fullRay c u t ≠ 0 ∧
      (potential c 0 < t → fullRay c u t = upperRay c u t) ∧
      quadraticMap c (fullRay c u t) = fullRay c (u^2) (2*t) := by
  obtain ⟨U,a,F,_,hm,ha,hl,hf⟩ := finite_patch hs hc ht
  obtain ⟨hp,hn,he⟩ := local_data hs hf ha hm hu hl
  exact ⟨hp,hn,he,local_dynamics hs hf ha hm hu hl⟩

end LeanLibrary.CompleteRays
