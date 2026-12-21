module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Comparison

/-! MarkedLogTransfer — Directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

theorem re_pos_ne (hl : 0 < L.re) : L ≠ 0 := by
  rintro rfl
  exact lt_irrefl _ hl

theorem Pair.inverse (h : Pair L M D) : Pair L⁻¹ M⁻¹ D := by
  have hl := re_pos_ne h.left
  have hm := re_pos_ne h.right
  have hL := norm_pos_iff.mpr hl
  have hM := norm_pos_iff.mpr hm
  constructor
  · rw [inv_re,normSq_eq_norm_sq]
    exact div_pos h.left (by positivity)
  · rw [inv_re,normSq_eq_norm_sq]
    exact div_pos h.right (by positivity)
  · rw [inv_sub_inv hl hm,norm_div,norm_mul,norm_sub_rev,div_pow,mul_pow,
      inv_re,inv_re,normSq_eq_norm_sq,normSq_eq_norm_sq,mul_div_assoc' D L.re,
      div_mul_div_comm]
    exact div_le_div_of_nonneg_right h.cost (by positivity)

theorem Pair.translate (h : Pair L M D) (ha : a.re = 0) : Pair (L-a) (M-a) D := by
  constructor
  · simpa [ha] using h.left
  · simpa [ha] using h.right
  · simpa [ha,sub_sub_sub_cancel_right] using h.cost

/-- All directions use the same paired lifts and the same exact constant. -/
theorem Pair.directions (h : Pair L M D) (ha : a.re = 0) :
    (stretch D)⁻¹ ≤ (‖L-a‖^2/L.re)/(‖M-a‖^2/M.re) ∧
    (‖L-a‖^2/L.re)/(‖M-a‖^2/M.re) ≤ stretch D := by
  have ht := (h.translate ha).inverse.symm.ratio
  have he : (‖L-a‖^2/L.re)/(‖M-a‖^2/M.re) = (M-a)⁻¹.re/(L-a)⁻¹.re := by
    rw [inv_re,inv_re,normSq_eq_norm_sq,normSq_eq_norm_sq,sub_re,sub_re,ha,sub_zero,sub_zero,
      div_eq_mul_inv _ (‖M-a‖^2/M.re),div_eq_mul_inv _ (L.re/‖L-a‖^2),
      inv_div,inv_div,mul_comm]
  rwa [he]

/-- A logarithm of least norm exists even on the cut. -/
theorem minimal (z : ℂ) : ‖log (exp z)‖ ≤ ‖z‖ := by
  have hre : (log (exp z)).re = z.re := by rw [log_re,norm_exp,Real.log_exp]
  have him : (log (exp z)).im ^ 2 ≤ z.im ^ 2 := by
    by_cases h : |z.im| < Real.pi
    · obtain ⟨hl,hu⟩ := abs_lt.mp h
      rw [log_exp hl hu.le]
    · apply sq_le_sq.mpr
      exact (abs_le.mpr ⟨(neg_pi_lt_log_im _).le,log_im_le_pi _⟩).trans (not_lt.mp h)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,normSq_apply,normSq_apply,hre]
  nlinarith

theorem small_log (h : ‖z‖ ≤ 1) : log (exp z) = z := by
  have hh := abs_lt.mp ((abs_im_le_norm z).trans h |>.trans_lt
    (show (1:ℝ) < Real.pi by linarith [Real.pi_gt_three]))
  exact log_exp hh.1 hh.2.le

end LeanLibrary.MarkedLogTransfer
