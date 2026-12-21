module

public import LeanLibrary.ComplexDynamics.RayAvoidance.Defs

public section

namespace LeanLibrary.RayAvoidance

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.RegularRayLift
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ExternalApproximants

theorem ray_disjoint {u d y : ℂ} {K : Set ℂ} {s B : ℝ}
    (hy : y ∈ Kᶜ) (hl : ∀ t : ℝ, 0 < t → t ≤ s → dynRay (seriesAt d) u t ∈ Kᶜ)
    (hm : ∀ t ∈ Icc s B, dynRay (seriesAt d) u t ∈ Kᶜ)
    (hb : ∀ z ∈ K, potential d z ≤ B)
    (he : ∀ t : ℝ, 0 < t → potential d (dynRay (seriesAt d) u t) = t) :
    Disjoint K (endTrace d u y) := by
  -- BEGIN PROOF
  refine Set.disjoint_left.mpr ?_
  rintro z hz (rfl | ⟨t, ht, rfl⟩)
  · exact hy hz
  · have htB := hb _ hz
    rw [he t ht] at htB
    rcases le_total t s with hts | hst
    · exact (hl t ht hts) hz
    · exact (hm t ⟨hst, htB⟩) hz
  -- END PROOF

end LeanLibrary.RayAvoidance
