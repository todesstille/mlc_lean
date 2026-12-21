module

public import LeanLibrary.ComplexDynamics.UpperRayBarrier.Cross
public import LeanLibrary.ComplexDynamics.UpperRayBarrier.Step
public import LeanLibrary.ComplexDynamics.UpperRayBarrier.Order
public import LeanLibrary.ComplexDynamics.UpperRayBarrier.Follow
public import LeanLibrary.ComplexDynamics.UpperRayBarrier.Scale

public section
noncomputable section

namespace LeanLibrary.UpperRayBarrier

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

variable {γ : ℝ → ℂ} {f : ℂ → ℂ} {x c u : ℂ} {a t s r D : ℝ} {p : ℕ}

theorem truncated_inside (hc : ContinuousOn γ (Ici a)) (hf : barrier f x r)
    (he : ∀ t : ℝ, a ≤ t → f (γ t) = γ (D*t))
    (hd : 1 < D) (ha : 0 < a) (hs : 0 < s) (hi : arcInside γ x r s D)
    {n : ℕ} (ht : a ≤ t) (hu : t ≤ D*s) (hn : s ≤ D^n*t) :
    γ t ∈ ball x r := by
  induction n generalizing t with
  | zero => exact hi t ⟨by simpa using hn,hu⟩
  | succ n ih =>
    by_cases hst : s ≤ t
    · exact hi t ⟨hst,hu⟩
    by_contra ho
    obtain ⟨b,hb,hb'⟩ := truncated_crossing hc ht (le_of_not_ge hst) ho (start_inside hd hs hi)
    obtain ⟨_,_,hq,hl⟩ := scale_crossing hd (ha.trans_le ht) hb hn
    exact truncated_step hf he (ht.trans hb.1) hb'
      (ih (truncated_order ha ht hb.1 hd) hq hl)

theorem upper_inside (hp : 0 < p) (hu : periodicDirection p u)
    (ha : 0 < a) (hc : potential c 0 < a) (hs : a ≤ s)
    (hf : barrier ((quadraticMap c)^[p]) x r)
    (hi : arcInside (upperRay c u) x r s (2^p)) : upperRay c u a ∈ ball x r := by
  have hd := stretch_scale hp
  obtain ⟨n,hn⟩ := time_reaches hd ha s
  exact truncated_inside (upper_tail_continuous hu.1 hc) hf (upper_follows hu hc)
    hd ha (ha.trans_le hs) hi le_rfl (truncated_order ha le_rfl hs hd) hn

end LeanLibrary.UpperRayBarrier
