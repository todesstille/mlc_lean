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

theorem regular_time {n : ℕ} {u y c : ℂ} {s r : ℝ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1)
    (hl : landsAt c u y) (hs : 0 < s) (hr : 0 < r) :
    ∃ b : ℝ, 0 < b ∧ (2:ℝ)^n*b ≤ s ∧
      ∀ᶠ d in 𝓝[mandelbrotSet] c, dynRay (seriesAt d) u b ∈ ball y r := by
  -- BEGIN PROOF
  have hlim : Tendsto (dynRay (seriesAt c) u) (𝓝[>] (0 : ℝ)) (𝓝 y) := hl
  have hD : 0 < (2 : ℝ)^n := by positivity
  have hsmall : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < s / (2 : ℝ)^n :=
    Iio_mem_nhds (div_pos hs hD)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have h : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ t < s / (2 : ℝ)^n ∧
      dynRay (seriesAt c) u t ∈ ball y r :=
    hpos.and ((hsmall.filter_mono nhdsWithin_le_nhds).and (hlim.eventually (ball_mem_nhds y hr)))
  obtain ⟨b, hb, hbs, hby⟩ := h.exists
  refine ⟨b, hb, ?_, ?_⟩
  · rw [mul_comm]
    exact ((lt_div_iff₀ hD).mp hbs).le
  · have hI : ({b} : Set ℝ) ⊆ Ioi 0 := by
      rintro _ rfl
      exact hb
    have hV : ∀ t ∈ ({b} : Set ℝ), dynRay (seriesAt c) u t ∈ ball y r := by
      rintro _ rfl
      exact hby
    exact (arc_stability hu hc isCompact_singleton hI isOpen_ball hV).mono
      (fun _ hd => hd b (mem_singleton b))
  -- END PROOF

end LeanLibrary.RegularRayLift
