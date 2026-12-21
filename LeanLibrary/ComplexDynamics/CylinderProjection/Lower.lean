module

public import LeanLibrary.ComplexDynamics.CylinderProjection.Defs

public section

namespace LeanLibrary.CylinderProjection

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.FixedPointSplitting
open LeanLibrary.SecondMultiplier
open LeanLibrary.MovingFixedPoint
open LeanLibrary.LogarithmicRotation

theorem tau_lower {a s w : ℂ} {B : ℝ} (hb : ‖s‖ ≤ B) (hf : ‖factor a w‖ = endScale a w)
    (ht : endScale a w < 1) :
    w ∈ regularSet a ∧ ‖tau a s w - s‖ ≤ B * endScale a w / (1 - endScale a w) := by
  -- BEGIN PROOF
  have hden : 1 - endScale a w ≤ ‖1 - factor a w‖ := by
    simpa only [norm_one, hf] using norm_sub_norm_le (1 : ℂ) (factor a w)
  have hpos : 0 < 1 - endScale a w := sub_pos.mpr ht
  have hne : 1 - factor a w ≠ 0 := norm_pos_iff.mp (hpos.trans_le hden)
  have he : tau a s w - s = s * factor a w / (1 - factor a w) := by
    rw [tau]
    field_simp [hne]
    ring
  have hscale : 0 ≤ endScale a w := hf ▸ norm_nonneg (factor a w)
  refine ⟨(sub_ne_zero.mp hne).symm, ?_⟩
  rw [he, norm_div, norm_mul, hf]
  calc
    _ ≤ ‖s‖ * endScale a w / (1 - endScale a w) :=
      div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) hscale) hpos hden
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb hscale) hpos.le
  -- END PROOF

end LeanLibrary.CylinderProjection
