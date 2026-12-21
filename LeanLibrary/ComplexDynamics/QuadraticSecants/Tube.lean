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

theorem chord_tube {S : Set ℂ} {f : ℂ → ℂ → ℝ} (hs : IsCompact S)
    (hl : ∀ x ∈ S, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball x r, ∀ w ∈ ball x r, 2 < f z w) :
    ∃ U : Set ℂ, IsOpen U ∧ S ⊆ U ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ z ∈ U, ∀ w : ℂ, dist z w < ρ → 2 < f z w := by
  -- BEGIN PROOF
  let E : Set (ℂ × ℂ) := {p | 2 < f p.2 (p.1 + p.2)}
  have hE : E ∈ 𝓝 (0 : ℂ) ×ˢ 𝓝ˢ S := by
    refine hs.mem_prod_nhdsSet_of_forall (fun x hx => ?_)
    obtain ⟨r, hr, hball⟩ := hl x hx
    refine Filter.mem_prod_iff.mpr ⟨ball 0 (r / 2), ball_mem_nhds _ (half_pos hr),
      ball x (r / 2), ball_mem_nhds _ (half_pos hr), ?_⟩
    rintro ⟨a, z⟩ ⟨ha, hz⟩
    have haz : a + z ∈ ball x r := by
      rw [mem_ball, dist_eq_norm, add_sub_assoc]
      have h₁ := mem_ball_zero_iff.mp ha
      have h₂ := mem_ball.mp hz
      rw [dist_eq_norm] at h₂
      linarith [norm_add_le a (z - x)]
    exact hball z (ball_subset_ball (half_lt_self hr).le hz) (a + z) haz
  obtain ⟨V, hV, W, hW, hsub⟩ := Filter.mem_prod_iff.mp hE
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨U, hU, hSU, hUW⟩ := mem_nhdsSet_iff_exists.mp hW
  refine ⟨U, hU, hSU, ρ, hρ, fun z hz w hw => ?_⟩
  have hh : (w - z, z) ∈ E :=
    hsub ⟨hball (mem_ball_zero_iff.mpr (by simpa only [dist_comm z w, dist_eq_norm] using hw)),
      hUW hz⟩
  simpa only [E, mem_setOf_eq, sub_add_cancel] using hh
  -- END PROOF

end LeanLibrary.QuadraticSecants
