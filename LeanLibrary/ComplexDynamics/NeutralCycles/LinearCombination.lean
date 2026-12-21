module

public import LeanLibrary.ComplexDynamics.NeutralCycles.Defs

public section

namespace LeanLibrary.NeutralCycles

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology
open LeanLibrary.MultiplierRegularity LeanLibrary.PrimitiveParameter LeanLibrary.PairedContraction

theorem cancel_normalized {c A B : ℂ} {P Q : Set ℂ} {H G : ℂ → ℂ}
    (h : Defect c P H A) (k : Defect c Q G B) (hb : B ≠ 0) :
    Invariant c (P ∪ Q) (fun w => H w + (-A/B) * G w) := by
  -- BEGIN PROOF
  let F : ℂ → ℂ := fun w ↦ H w + (-A/B) * G w
  have hscale (w : ℂ) : B * F w = B * H w + (-A) * G w := by
    change B * (H w + (-A/B) * G w) = B * H w + (-A) * G w
    rw [mul_add, ← mul_assoc, mul_comm B (-A/B), div_mul_cancel₀ _ hb]
  intro w hw hmem
  change (2*w)^2 * F (quadraticMap c w) = F w + F (-w)
  apply mul_left_cancel₀ hb
  rw [mul_left_comm B ((2*w)^2), mul_add B (F w) (F (-w)), hscale, hscale, hscale]
  exact cancel_defects h k w hw hmem
  -- END PROOF

end LeanLibrary.NeutralCycles
