module

public import LeanLibrary.ComplexDynamics.FreeLanding.Sequence
public import LeanLibrary.ComplexDynamics.FreeLanding.Identify
public import LeanLibrary.ComplexDynamics.FreeLanding.Bound
public import LeanLibrary.ComplexDynamics.FreeLanding.Choose
public import LeanLibrary.ComplexDynamics.FreeLanding.Analytic
public import LeanLibrary.ComplexDynamics.FreeLanding.Inside

public section
noncomputable section

namespace LeanLibrary.FreeLanding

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
open LeanLibrary.CompleteRays
open LeanLibrary.FarParameter
open LeanLibrary.FarSeparation
open LeanLibrary.FarLanding
open LeanLibrary.FiniteRayCuts
open LeanLibrary.FreeComponents
open LeanLibrary.RayNormalFamily

variable {A : Set ℂ} {c u : ℂ}

theorem free_branch (h : FiniteCuts A) (hu : u ∈ A) :
    ∃ f, FarBranch A u f ∧ ∀ c ∈ freeParameters A, FullLands c u (f c) := by
  obtain ⟨_,f,_,hf,_⟩ := sample_branch h hu sample_thin
  refine ⟨f,hf,?_⟩
  intro d hd
  have he : ∀ x ∈ endPoints (fullRay d u), x = f d := by
    intro x hx
    obtain ⟨t,ht,hl⟩ := sample_cluster hx
    exact sample_identifies h hu hd hf ht hl
  have hs : (endPoints (fullRay d u)).Subsingleton :=
    fun x hx y hy => (he x hx).trans (he y hy).symm
  obtain ⟨x,hx,hl⟩ := converges_of_subsingleton (isCompact_closedBall _ _)
    (ray_compact_tail h.system hu hd) hs
  rw [← he x hx]
  exact hl

theorem full_lands (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A) :
    FullLands c u (freeTip c u) := by
  obtain ⟨_,_,hl⟩ := free_branch h hu
  rw [tip_choice (hl c hc)]
  exact hl c hc

theorem free_analytic (h : FiniteCuts A) (hu : u ∈ A) :
    AnalyticOnNhd ℂ (fun d => freeTip d u) (freeParameters A) := by
  obtain ⟨f,hf,hl⟩ := free_branch h hu
  exact tip_analytic_of_branch hf (fun d hd => tip_choice (hl d hd))

theorem free_lands_inside (h : FiniteCuts A) (hu : u ∈ A) (hc : c ∈ freeParameters A)
    (hm : c ∈ mandelbrotSet) : landsAt c u (freeTip c u) :=
  lands_inside h.system hu hc hm (full_lands h hu hc)

end LeanLibrary.FreeLanding
