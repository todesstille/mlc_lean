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

theorem sphere_distance {K : Set ℂ} {f : ℂ → ℂ} {x : ℂ} (hk : IsCompact K)
    (hc : Continuous f) (hn : ∀ z ∈ K, f z ≠ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ < dist (f z) x := by
  -- BEGIN PROOF
  have hx : x ∈ (f '' K)ᶜ := by
    rintro ⟨z, hz, he⟩
    exact hn z hz he
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hk.image hc).isClosed.isOpen_compl x hx
  refine ⟨r / 2, by positivity, ?_⟩
  intro z hz
  have hle : r ≤ dist (f z) x :=
    le_of_not_gt (fun h => hball (Metric.mem_ball.mpr h) (mem_image_of_mem f hz))
  linarith
  -- END PROOF

end LeanLibrary.UniformRayEnds
