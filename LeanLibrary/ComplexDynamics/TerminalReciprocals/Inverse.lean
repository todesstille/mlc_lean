module

public import LeanLibrary.ComplexDynamics.CopyDiameterLimit.Result

/-! Part II, Appendix A. Comparing the reciprocals of two terminal logarithms via their parents. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalReciprocals

open Complex Function Set Filter Metric Topology

open LeanLibrary.MarkedLogTransfer

open LeanLibrary.SatelliteTower LeanLibrary.InfiniteSatelliteMarks LeanLibrary.TowerCriticalVisits
open LeanLibrary.SatelliteNesting LeanLibrary.Tuning LeanLibrary.RationalAttachments
open LeanLibrary.ReturnLocus LeanLibrary.ClosedWake LeanLibrary.HyperbolicComponents
variable {p : ℕ → ℕ} {H : ℕ → Set ℂ} {θ : ℕ → ℚ} {r : ℕ → ℂ}
variable {S : ∀ i, LevelSector p H θ r i} {i j : ℕ} {z : ℂ}

open LeanLibrary.FullCopyMarks

open LeanLibrary.RationalSatelliteChains LeanLibrary.FixedCopyStart LeanLibrary.ReadingPhysicalMarks
open LeanLibrary.CardioidPortrait LeanLibrary.MandelbrotConnected
variable {n k b d : ℕ} {Q C w R E t B : ℝ}

open LeanLibrary.SatellitePlanes

variable {P : Plane}

open LeanLibrary.PhysicalTransfer

variable {A : System} {δ : ℝ}

open LeanLibrary.PhysicalCriterion LeanLibrary.TransferLoss
open LeanLibrary.ParentLogExpansion
variable {x y a L M X Y : ℂ} {Z D μ : ℝ} {l : ℕ}

/-- The factor 2 here pays for replacing the inverse of the parent
displacement by the inverse of the child logarithm. -/
theorem inverse_error (hx : x ≠ 0) (he : ‖X-x‖ ≤ C*‖x‖^2)
    (ht : C*‖x‖ ≤ 1/2) :
    X ≠ 0 ∧ ‖x‖ ≤ 2*‖X‖ ∧ ‖X⁻¹-x⁻¹‖ ≤ 2*C := by
  have hp := norm_pos_iff.mpr hx
  have hl : ‖x‖ ≤ 2*‖X‖ := by
    have hh := norm_le_norm_sub_add x X
    rw [norm_sub_rev] at hh
    linarith [mul_le_mul_of_nonneg_right ht hp.le]
  have hX := norm_pos_iff.mp (by linarith : 0 < ‖X‖)
  refine ⟨hX,hl,?_⟩
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) (by positivity)
  rw [inv_sub_inv hX hx,norm_div,norm_mul,norm_sub_rev,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr hX) hp)]
  exact he.trans (by linarith [mul_le_mul_of_nonneg_right hl (mul_nonneg hc hp.le)])

theorem scaled_distance (a L M : ℂ) (hZ : 0 < Z) :
    ‖scaled a L Z - scaled a M Z‖ = Z^2*‖L-M‖ := by
  rw [scaled,scaled,← mul_sub,sub_sub_sub_cancel_left,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_of_nonneg hZ.le,norm_sub_rev]

def fee (C : ℝ) := 4*price C + 4*C

theorem fee_pos (hc : 1 ≤ C) : 0 < fee C := by
  unfold fee
  linarith [price_ge hc]

theorem reciprocal (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w)
    (hd : D ≤ C*w^2) (hz : 0 < Z) (hx : x ≠ 0) (hy : y ≠ 0)
    (ex : ‖scaled a L Z-x‖ ≤ C*‖x‖^2) (ey : ‖scaled a M Z-y‖ ≤ C*‖y‖^2)
    (tx : C*‖x‖ ≤ 1/2) (ty : C*‖y‖ ≤ 1/2)
    (hx' : L.re ≤ C*(‖x‖/Z)^2) (hy' : M.re ≤ C*(‖y‖/Z)^2) :
    ‖x⁻¹-y⁻¹‖ ≤ fee C*w := by
  let X := scaled a L Z
  let Y := scaled a M Z
  obtain ⟨hX,h1,e1⟩ := inverse_error hx ex tx
  obtain ⟨hY,h2,e2⟩ := inverse_error hy ey ty
  have hg := h.fine hc hw hd (by positivity) (by positivity) hy' hx'
  have hp : 0 ≤ price C := zero_le_one.trans (price_ge hc)
  have he : ‖X⁻¹-Y⁻¹‖ ≤ 4*price C*w := by
    rw [inv_sub_inv hX hY,norm_div,norm_mul,norm_sub_rev,
      div_le_iff₀ (mul_pos (norm_pos_iff.mpr hX) (norm_pos_iff.mpr hY)),scaled_distance _ _ _ hz]
    calc
      _ ≤ Z^2*(price C*(w*(‖y‖/Z))*(‖x‖/Z)) := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
      _ = price C*w*(‖x‖*‖y‖) := by field_simp
      _ ≤ price C*w*((2*‖X‖)*(2*‖Y‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  rw [norm_sub_rev] at e1
  have hh := norm_sub_le_norm_sub_add_norm_sub x⁻¹ X⁻¹ y⁻¹
  have hj := norm_sub_le_norm_sub_add_norm_sub X⁻¹ Y⁻¹ y⁻¹
  unfold fee
  unfold X Y at *
  nlinarith

end LeanLibrary.TerminalReciprocals
