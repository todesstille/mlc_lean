module

public import LeanLibrary.ComplexDynamics.ExteriorBranch.Lift

/-! Inner radius and the quantitative cost of reaching a large value. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorBranch

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

theorem projection (φ : ℂ → ℂ) (hu : u ∈ X) :
    project (step φ u) = 1.14 / normal φ (label u) := by
  rw [project,step_sq φ hu,normal_eq hu]
  rw [div_mul_eq_div_div]
  norm_num

theorem size_product (hφ : IsNormalizer φ) (hu : u ∈ X) :
    ‖project (step φ u)‖ * ‖normal φ (label u)‖ = 1.14 := by
  have ht := (label_spec hu).1
  have hn := normal_schlicht hφ
  have he : normal φ (label u) ≠ 0 := by
    rw [← hn.map_zero]
    exact hn.injOn.ne (mem_ball_zero_iff.mpr (disk_small ht)) (mem_ball_self one_pos) ht.1
  rw [projection _ hu,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr he)]
  norm_num

theorem size (hφ : IsNormalizer φ) (hu : u ∈ X) :
    1.14*(1-‖label u‖)^2 ≤ ‖project (step φ u)‖ * ‖label u‖ ∧
    ‖project (step φ u)‖ * ‖label u‖ ≤ 1.14*(1+‖label u‖)^2 := by
  have ht := (label_spec hu).1
  have hr := disk_small ht
  have hn := norm_nonneg (label u)
  obtain ⟨hl,hh⟩ := Complex.norm_bounds_of_isSchlicht (normal_schlicht hφ)
    (mem_ball_zero_iff.mpr hr)
  have he := size_product hφ hu
  rw [← he,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left ((le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hr))).mp hh)
    (norm_nonneg _),mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity)).mp hl) (norm_nonneg _)⟩

theorem inner (hφ : IsNormalizer φ) (hu : u ∈ X) :
    1/20 < ‖project (step φ u)‖ := by
  have ht := (label_spec hu).1.2
  have he := (size hφ hu).1
  by_contra! hle
  nlinarith [mul_le_mul_of_nonneg_right hle (norm_nonneg (label u))]

theorem far (hφ : IsNormalizer φ) (hu : u ∈ X)
    (hh : 266 ≤ ‖project (step φ u)‖) : ‖label u‖ < 1/200 := by
  have ht := (label_spec hu).1.2
  have he := (size hφ hu).2
  have hl := mul_le_mul_of_nonneg_right hh (norm_nonneg (label u))
  have hs : ‖label u‖ < 0.02 := by nlinarith [norm_nonneg (label u)]
  nlinarith

end LeanLibrary.ExteriorBranch
