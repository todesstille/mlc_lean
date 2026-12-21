module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem cover_half {φ : ℂ → ℂ} (hφ : IsNormalizer φ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) (1/2)) :
    ∃ z ∈ ball (0 : ℂ) 1, φ (diskParam z) = w := by
  -- BEGIN PROOF
  have hw' : (-w / 2 : ℂ) ∈ ball 0 (1/4) := by
    rw [mem_ball_zero_iff, norm_div, norm_neg, Complex.norm_two]
    linarith [mem_ball_zero_iff.mp hw]
  obtain ⟨z, hz, he⟩ := ball_one_fourth_subset_image_of_isSchlicht (normal_schlicht hφ) hw'
  refine ⟨z, hz, ?_⟩
  rw [normalized] at he
  linear_combination (-2 : ℂ) * he
  -- END PROOF

end LeanLibrary.NearParabolicFamily
