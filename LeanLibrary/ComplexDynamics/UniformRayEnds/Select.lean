module

public import LeanLibrary.ComplexDynamics.UniformRayEnds.Defs

public section

namespace LeanLibrary.UniformRayEnds

open Complex Function Filter Set Metric Topology
open scoped Topology
open LeanLibrary.ExternalSeries LeanLibrary.DynamicalRays LeanLibrary.CanonicalRays
open LeanLibrary.RayBarrier LeanLibrary.RepellingBarrier LeanLibrary.RayPersistence
open LeanLibrary.RayAccumulation LeanLibrary.RationalLanding LeanLibrary.RayReturn
open LeanLibrary.ExternalEscape

theorem persistent_start {u x c : ℂ} {D r : ℝ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hl : landsAt c u x) (hd : 1 < D) (hr : 0 < r) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ d in 𝓝[mandelbrotSet] c, arcInside (dynRay (seriesAt d) u) x r s D := by
  -- BEGIN PROOF
  obtain ⟨s, hs, hinit⟩ := start_arc hd hr hl
  exact ⟨s, hs, stable_arc hc hu hs hinit⟩
  -- END PROOF

end LeanLibrary.UniformRayEnds
