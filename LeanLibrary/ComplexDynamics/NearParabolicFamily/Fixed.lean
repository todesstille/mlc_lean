module

public import LeanLibrary.ComplexDynamics.NearParabolicFamily.Defs

public section

namespace LeanLibrary.NearParabolicFamily

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal

theorem fixed_slope {h : ℂ → ℂ} {l z : ℂ} (hl : l ≠ 0) (hz : z ≠ 0)
    (he : l*z * slopeMap h (l*z) = h (l*z)) :
    twist h l z = z ↔ slopeMap h (l*z) = l⁻¹ := by
  -- BEGIN PROOF
  rw [twist, ← he, mul_right_comm l z (slopeMap h (l * z))]
  constructor
  · intro hf
    have hmul : l * slopeMap h (l * z) = 1 :=
      mul_right_cancel₀ hz (hf.trans (one_mul z).symm)
    apply mul_left_cancel₀ hl
    rw [hmul, mul_inv_cancel₀ hl]
  · intro hf
    rw [hf, mul_inv_cancel₀ hl, one_mul]
  -- END PROOF

end LeanLibrary.NearParabolicFamily
