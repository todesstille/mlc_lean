module

public import LeanLibrary.ComplexDynamics.RegularRayLift.Defs

public section

namespace LeanLibrary.RegularRayLift

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.UniformRayEnds
open LeanLibrary.CompactRayArc LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalEscape

theorem nearby_landing {u x c : ℂ} (h : UniformEnd c u x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ z, landsAt d u z → z ∈ ball x ε := by
  -- BEGIN PROOF
  obtain ⟨s, hs, hb⟩ := h (ε / 2) (by positivity)
  filter_upwards [hb] with d hd
  intro z hz
  exact closedBall_subset_ball (by linarith : ε / 2 < ε) (inside_limit hs hd hz)
  -- END PROOF

end LeanLibrary.RegularRayLift
