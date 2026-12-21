module

public import LeanLibrary.ComplexDynamics.RayBarrier.Cross
public import LeanLibrary.ComplexDynamics.RayBarrier.Time
public import LeanLibrary.ComplexDynamics.RayBarrier.Impossible
public import LeanLibrary.ComplexDynamics.RayBarrier.Reach
public import LeanLibrary.ComplexDynamics.RayBarrier.Start
public import LeanLibrary.ComplexDynamics.RayBarrier.Limit

public section
noncomputable section

namespace LeanLibrary.RayBarrier

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc

variable {f : ℂ → ℂ} {γ : ℝ → ℂ} {x y : ℂ} {t s D r : ℝ}

theorem arc_trapped (hc : ContinuousOn γ (Ioi 0)) (hf : barrier f x r)
    (he : follows f γ D) (hd : 1 < D) (hs : 0 < s) (hi : arcInside γ x r s D)
    {n : ℕ} (ht : 0 < t) (hu : t ≤ D*s) (hn : s ≤ D^n*t) :
    γ t ∈ ball x r := by
  induction n generalizing t with
  | zero =>
    exact hi t ⟨by simpa using hn,hu⟩
  | succ n ih =>
    by_cases hst : s ≤ t
    · exact hi t ⟨hst,hu⟩
    by_contra ho
    obtain ⟨b,hb,hb'⟩ := cross_sphere hc ht (le_of_not_ge hst) ho (start_inside hd hs hi)
    obtain ⟨hb0,hp,hq,hl⟩ := scale_crossing hd ht hb hn
    exact barrier_contradiction hf he hb0 hb' (ih hp hq hl)

theorem tail_inside (hc : ContinuousOn γ (Ioi 0)) (hf : barrier f x r)
    (he : follows f γ D) (hd : 1 < D) (hs : 0 < s) (hi : arcInside γ x r s D)
    (t : ℝ) (ht : 0 < t) (hu : t ≤ s) : γ t ∈ ball x r := by
  obtain ⟨n,hn⟩ := time_reaches hd ht s
  exact arc_trapped hc hf he hd hs hi ht (hu.trans (by nlinarith)) hn

theorem landing_inside (hc : ContinuousOn γ (Ioi 0)) (hf : barrier f x r)
    (he : follows f γ D) (hd : 1 < D) (hs : 0 < s) (hi : arcInside γ x r s D)
    (hl : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 y)) :
    y ∈ closedBall x r :=
  inside_limit hs (tail_inside hc hf he hd hs hi) hl

end LeanLibrary.RayBarrier
