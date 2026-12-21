module

public import LeanLibrary.ComplexDynamics.PairedContraction.Defs

public section

namespace LeanLibrary.PairedContraction

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter

theorem cancel_defects {P Q : Set ℂ} {c : ℂ} {H G : ℂ → ℂ} {A B : ℂ}
    (h : ∀ w : ℂ, w ≠ 0 → quadraticMap c w ∉ P →
      (2*w)^2 * (H (quadraticMap c w) - A / (quadraticMap c w - c)) = H w + H (-w))
    (g : ∀ w : ℂ, w ≠ 0 → quadraticMap c w ∉ Q →
      (2*w)^2 * (G (quadraticMap c w) - B / (quadraticMap c w - c)) = G w + G (-w)) :
    Invariant c (P ∪ Q) (fun w => B * H w + (-A) * G w) := by
  -- BEGIN PROOF
  intro w hw hmem
  have hh := h w hw (fun hp ↦ hmem (Or.inl hp))
  have hg := g w hw (fun hq ↦ hmem (Or.inr hq))
  simp only [div_eq_mul_inv] at hh hg
  dsimp only
  linear_combination B * hh - A * hg
  -- END PROOF

end LeanLibrary.PairedContraction
