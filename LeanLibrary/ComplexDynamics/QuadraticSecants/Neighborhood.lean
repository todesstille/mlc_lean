module

public import LeanLibrary.ComplexDynamics.QuadraticSecants.Defs

public section

namespace LeanLibrary.QuadraticSecants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExteriorLogarithm
open LeanLibrary.DiskOmission
open LeanLibrary.PostcriticalDisk
open LeanLibrary.JuliaExpansion

theorem chord_neighborhood {c x : ℂ} {n : ℕ}
    (hc : Continuous (fun p : ℂ × ℂ => chordFactor c n p.1 p.2))
    (hx : 4 < ‖chordFactor c n x x‖) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r, ∀ w ∈ ball x r, 2 < ‖chordFactor c n z w‖ := by
  -- BEGIN PROOF
  have hnorm : Continuous (fun p : ℂ × ℂ => ‖chordFactor c n p.1 p.2‖) := hc.norm
  have htwo : 2 < ‖chordFactor c n x x‖ := (by norm_num : (2 : ℝ) < 4).trans hx
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (x, x), 2 < ‖chordFactor c n p.1 p.2‖ :=
    hnorm.continuousAt.eventually (lt_mem_nhds htwo)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨r, hr, fun z hz w hw => hball (y := (z, w)) ?_⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff]
  exact ⟨hz, hw⟩
  -- END PROOF

end LeanLibrary.QuadraticSecants
