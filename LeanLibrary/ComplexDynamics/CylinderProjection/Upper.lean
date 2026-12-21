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

theorem tau_upper {a s w : ℂ} {B : ℝ} (hb : ‖s‖ ≤ B) (hf : ‖factor a w‖ = endScale a w)
    (ht : 1 < endScale a w) :
    w ∈ regularSet a ∧ ‖tau a s w‖ ≤ B / (endScale a w - 1) := by
  -- BEGIN PROOF
  have hden := norm_sub_norm_le (factor a w) (1 : ℂ)
  rw [hf, norm_one, norm_sub_rev] at hden
  have hpos := sub_pos.mpr ht
  have hne : 1 - factor a w ≠ 0 := norm_pos_iff.mp (hpos.trans_le hden)
  refine ⟨(sub_ne_zero.mp hne).symm, ?_⟩
  rw [tau, norm_div]
  exact (div_le_div_of_nonneg_left (norm_nonneg s) hpos hden).trans
    (div_le_div_of_nonneg_right hb hpos.le)
  -- END PROOF

end LeanLibrary.CylinderProjection
