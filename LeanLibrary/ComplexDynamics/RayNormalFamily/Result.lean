module

public import LeanLibrary.ComplexDynamics.RayNormalFamily.Bound
public import LeanLibrary.ComplexDynamics.RayNormalFamily.Select
public import LeanLibrary.ComplexDynamics.RayNormalFamily.Identify
public import LeanLibrary.ComplexDynamics.RayNormalFamily.Local
public import LeanLibrary.ComplexDynamics.RayNormalFamily.Extend
public import LeanLibrary.ComplexDynamics.RayNormalFamily.Seed

public section
noncomputable section

namespace LeanLibrary.RayNormalFamily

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

variable {A : Set ℂ} {u : ℂ} {t : ℕ → ℝ} {f g : ℂ → ℂ}

theorem sample_branch (h : FiniteCuts A) (hu : u ∈ A) (ht : TimeSample t) :
    ∃ (s : ℕ → ℕ) (f : ℂ → ℂ), StrictMono s ∧ FarBranch A u f ∧
      ∀ c ∈ freeParameters A, Tendsto (fun n => fullRay c u (t (s n))) atTop (𝓝 (f c)) := by
  obtain ⟨s,F,hi,ha,hl⟩ := sample_montel h.system hu ht (sample_local_bound h.system hu ht)
  exact ⟨s,F,hi,⟨ha,fun c hc hd => far_branch_limit h.system hu ht hi hc hd (hl c hc)⟩,hl⟩

theorem unique_far_branch (h : FiniteCuts A) (hf : FarBranch A u f) (hg : FarBranch A u g) :
    EqOn f g (freeParameters A) := by
  intro c hc
  obtain ⟨d,hd,he⟩ := part_far h hc
  exact far_extend hf.analytic hg.analytic hc hd
    (far_agreement hf hg (connectedComponentIn_subset _ _ hd) he)

end LeanLibrary.RayNormalFamily
