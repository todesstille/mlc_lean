module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Directions

/-! MarkedLogTransfer — Price. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

/-- Absorb additive terms in K into one constant, independent of periods. -/
def price (C : ℝ) := (C+2)*C

theorem price_ge (hc : 1 ≤ C) : 1 ≤ price C := by unfold price; nlinarith

theorem stretch_le (hw : 1 ≤ w) (hd : 0 ≤ D) (hD : D ≤ C*w^2) :
    stretch D ≤ (C+2)*w^2 := by
  apply (stretch_specs hd).2.2.trans
  nlinarith

/-- x is either the size of the logarithm or the scaled size of a child. -/
theorem Pair.coarse {x : ℝ} (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w)
    (hD : D ≤ C*w^2) (hm : M.re ≤ C*x^2) :
    ‖L-M‖ ≤ price C*(w*x)^2 ∧ L.re ≤ price C*(w*x)^2 := by
  have hk := stretch_le hw h.nonneg hD
  have hh : stretch D * M.re ≤ price C*(w*x)^2 := by
    calc
      _ ≤ ((C+2)*w^2)*(C*x^2) :=
        mul_le_mul hk hm h.right.le (by have := h.nonneg; positivity)
      _ = _ := by unfold price; ring
  exact ⟨h.bound.1.trans ((mul_le_mul_of_nonneg_right (by linarith : stretch D-1 ≤ stretch D)
    h.right.le).trans hh),h.control.trans hh⟩

theorem Pair.fine {x y : ℝ} (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w)
    (hD : D ≤ C*w^2) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hm : M.re ≤ C*x^2) (hl : L.re ≤ C*y^2) :
    ‖L-M‖ ≤ price C*(w*x)*y := by
  have hL := h.left
  have hM := h.right
  have h0 := h.nonneg
  have hh : D ≤ (C+2)^2*w^2 :=
    hD.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by unfold price; positivity)
  calc
    _ ≤ _ := h.cost
    _ ≤ (C+2)^2*w^2*(C*y^2)*(C*x^2) := by gcongr
    _ = _ := by unfold price; ring

theorem Pair.reciprocal (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w)
    (hD : D ≤ C*w^2) (hm : M.re ≤ C*‖M‖^2) (hl : L.re ≤ C*‖L‖^2) :
    ‖L⁻¹-M⁻¹‖ ≤ price C*w := by
  have hx := re_pos_ne h.left
  have hy := re_pos_ne h.right
  rw [inv_sub_inv hx hy,norm_div,norm_mul,norm_sub_rev,div_le_iff₀
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))]
  exact (h.fine hc hw hD (norm_nonneg _) (norm_nonneg _) hm hl).trans_eq (by ring)

end LeanLibrary.MarkedLogTransfer
