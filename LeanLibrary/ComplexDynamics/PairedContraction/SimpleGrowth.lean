module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem growth_simple {p : ℕ} {z d : ℕ → ℂ}
    (h : ∀ v, Growth (cycleCut p z d) (form p z v)) (u : ℕ → ℂ) : Growth (cycleCut p z d) (simpleForm p z u) := by
  -- BEGIN PROOF
  have heq (w : ℂ) : simpleForm p z u w = form p z u w - form p z (fun _ ↦ 0) w := by
    unfold simpleForm form
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    simp only [polar, zero_div, add_zero, add_sub_cancel_left]
  obtain ⟨C, hC, hc⟩ := h u
  obtain ⟨C₀, hC₀, hc₀⟩ := h (fun _ ↦ 0)
  refine ⟨C + C₀, add_nonneg hC hC₀, fun R t ht ht₁ w hw ↦ ?_⟩
  rw [heq, add_div]
  exact (norm_sub_le _ _).trans (add_le_add (hc R t ht ht₁ w hw) (hc₀ R t ht ht₁ w hw))
  -- END PROOF

end LeanLibrary.PairedContraction
