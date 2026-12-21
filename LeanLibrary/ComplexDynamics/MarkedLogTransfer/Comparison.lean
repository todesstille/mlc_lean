module

public import LeanLibrary.ComplexDynamics.SectorClocks.Result

/-! Part I, §2. Exact multiplier comparison and transfer at a marked level. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

/-- The measured logarithms need not be principal. -/
structure Pair (L M : ℂ) (D : ℝ) : Prop where
  left : 0 < L.re
  right : 0 < M.re
  cost : ‖L-M‖^2 ≤ D*L.re*M.re

def stretch (D : ℝ) := 1 + D/2 + Real.sqrt (D + D^2/4)

theorem Pair.nonneg (h : Pair L M D) : 0 ≤ D := by
  by_contra! hD
  have hn := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hD h.left) h.right
  exact hn.not_ge ((sq_nonneg _).trans h.cost)

theorem stretch_specs (hd : 0 ≤ D) :
    1 ≤ stretch D ∧ (stretch D-1)^2 = D*stretch D ∧ stretch D ≤ D+2 := by
  have hn : 0 ≤ D+D^2/4 := by positivity
  have hl := Real.sqrt_nonneg (D+D^2/4)
  have he := Real.sq_sqrt hn
  have hu : Real.sqrt (D+D^2/4) ≤ 1 + D/2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by nlinarith⟩
  unfold stretch
  exact ⟨by linarith,by nlinarith,by linarith⟩

theorem Pair.symm (h : Pair L M D) : Pair M L D := by
  refine ⟨h.right,h.left,?_⟩
  rw [norm_sub_rev, mul_right_comm]
  exact h.cost

theorem Pair.control (h : Pair L M D) : L.re ≤ stretch D*M.re := by
  obtain ⟨hk,he,_⟩ := stretch_specs h.nonneg
  have hh : (L.re-M.re)^2 ≤ D*L.re*M.re := by
    have hu := abs_re_le_norm (L-M)
    rw [sub_re] at hu
    exact (sq_le_sq.mpr (hu.trans (le_abs_self _))).trans h.cost
  have hp : (L.re-stretch D*M.re)*(stretch D*L.re-M.re) ≤ 0 := by
    have hx := mul_le_mul_of_nonneg_left hh (show 0 ≤ stretch D by linarith)
    linarith only [hx,congrArg (fun x : ℝ => x*L.re*M.re) he]
  by_contra! hbad
  have h₁ := le_mul_of_one_le_left h.right.le hk
  have h₂ := le_mul_of_one_le_left h.left.le hk
  exact hp.not_gt (mul_pos (sub_pos.mpr hbad) (sub_pos.mpr ((h₁.trans_lt hbad).trans_le h₂)))

theorem Pair.ratio (h : Pair L M D) :
    (stretch D)⁻¹ ≤ L.re/M.re ∧ L.re/M.re ≤ stretch D := by
  have hk := lt_of_lt_of_le zero_lt_one (stretch_specs h.nonneg).1
  rw [inv_le_iff_one_le_mul₀ hk, mul_comm _ (stretch D), ← mul_div_assoc, le_div_iff₀ h.right,one_mul,
      div_le_iff₀ h.right]
  exact ⟨h.symm.control, h.control⟩

theorem Pair.bound (h : Pair L M D) :
    ‖L-M‖ ≤ (stretch D-1)*M.re ∧ ‖L-M‖ ≤ Real.sqrt D * Real.sqrt (L.re*M.re) := by
  obtain ⟨hk,he,_⟩ := stretch_specs h.nonneg
  have hd := h.nonneg
  have hm := h.right
  constructor
  · have hh : ‖L-M‖^2 ≤ ((stretch D-1)*M.re)^2 := by
      rw [mul_pow,he]
      exact h.cost.trans (by
        calc
          _ ≤ D*(stretch D*M.re)*M.re := by gcongr; exact h.control
          _ = _ := by ring)
    exact le_of_sq_le_sq hh (mul_nonneg (by linarith) hm.le)
  · rw [← Real.sqrt_mul hd, ← mul_assoc]
    exact Real.le_sqrt_of_sq_le h.cost

end LeanLibrary.MarkedLogTransfer
