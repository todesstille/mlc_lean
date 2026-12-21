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

theorem compact_roof {K : Set ℂ} (hk : IsCompact K) :
    ∃ B : ℝ, ∀ d ∈ mandelbrotSet, ∀ z ∈ K, potential d z ≤ B := by
  -- BEGIN PROOF
  have hc := (isCompact_mandelbrotSet.prod hk).bddAbove_image continuous_green_pair.continuousOn
  obtain ⟨B, hB⟩ := bddAbove_def.mp hc
  exact ⟨B, fun d hd z hz => hB _ ⟨(d, z), ⟨hd, hz⟩, rfl⟩⟩
  -- END PROOF

end LeanLibrary.RayAvoidance
