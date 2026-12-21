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

theorem image_small {n : ℕ} {u d x : ℂ} {b s δ : ℝ} (hd : d ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hb : (2:ℝ)^n*b ≤ s)
    (hi : ∀ t : ℝ, 0 < t → t ≤ s → dynRay (seriesAt d) (squareIter n u) t ∈ ball x δ) :
    ∀ t : ℝ, 0 < t → t ≤ b →
      (quadraticMap d)^[n] (dynRay (seriesAt d) u t) ∈ ball x δ := by
  -- BEGIN PROOF
  intro t ht ht'
  rw [ray_iterate (chosen_chart hd).toExternalSeries hu ht n]
  have hD : 0 < (2 : ℝ)^n := by positivity
  exact hi _ (mul_pos hD ht) ((mul_le_mul_of_nonneg_left ht' hD.le).trans hb)
  -- END PROOF

end LeanLibrary.RegularRayLift
