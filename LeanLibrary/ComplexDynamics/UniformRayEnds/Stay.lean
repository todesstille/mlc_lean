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

theorem persistent_tail {u x d : ℂ} {n : ℕ} {r s ε : ℝ} (hm : d ∈ mandelbrotSet)
    (hu : ‖u‖ = 1) (he : squareIter n u = u) (hd : 1 < (2:ℝ)^n)
    (hb : barrier ((quadraticMap d)^[n]) x r) (hs : 0 < s)
    (hi : arcInside (dynRay (seriesAt d) u) x r s (2^n)) (hr : r < ε) :
    ∀ t : ℝ, 0 < t → t ≤ s → dynRay (seriesAt d) u t ∈ ball x ε := by
  -- BEGIN PROOF
  obtain ⟨hc, hf⟩ := periodic_arc hm hu he
  intro t ht ht'
  exact ball_subset_ball hr.le (tail_inside hc hb hf hd hs hi t ht ht')
  -- END PROOF

end LeanLibrary.UniformRayEnds
