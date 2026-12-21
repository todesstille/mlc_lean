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

theorem sphere_motion {n : ℕ} {c x y : ℂ} {r δ : ℝ}
    (hs : ∀ z ∈ sphere y r, δ < dist ((quadraticMap c)^[n] z) x) :
    ∀ᶠ d in 𝓝[mandelbrotSet] c, ∀ z ∈ sphere y r, δ < dist ((quadraticMap d)^[n] z) x := by
  -- BEGIN PROOF
  exact (tube_open (isCompact_sphere y r) (barrier_open n x δ) hs).filter_mono nhdsWithin_le_nhds
  -- END PROOF

end LeanLibrary.UniformRayEnds
