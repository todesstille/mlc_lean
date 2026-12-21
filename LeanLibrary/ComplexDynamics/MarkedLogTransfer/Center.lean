module

public import LeanLibrary.ComplexDynamics.MarkedLogTransfer.Reciprocal

/-! MarkedLogTransfer — Center. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.MarkedLogTransfer

open Complex Function Set Filter Metric Topology
variable {L M z a : ℂ} {A D K C w R Z T B δ : ℝ}

/-- The factor 7 can cover either sign of the unit numerator. -/
def amplitude (C : ℝ) := 2*(7+C)

def overhead (C : ℝ) := price C*(amplitude C)^2 + C

theorem amplitude_ge (hc : 1 ≤ C) : 1 ≤ amplitude C := by unfold amplitude; linarith

theorem overhead_bounds (hc : 1 ≤ C) :
    C + price C * amplitude C ≤ overhead C ∧
    C * (amplitude C)^2 ≤ overhead C ∧ C + price C ≤ overhead C := by
  have ha := amplitude_ge hc
  have hp := price_ge hc
  have hp' : C ≤ price C := by unfold price; nlinarith
  unfold overhead
  have h0 : 0 ≤ price C := by linarith
  have hh := mul_le_mul_of_nonneg_left (show amplitude C ≤ amplitude C ^ 2 by nlinarith) h0
  have he := mul_le_mul_of_nonneg_right hp' (sq_nonneg (amplitude C))
  have hg := mul_le_mul_of_nonneg_left (show 1 ≤ amplitude C ^ 2 by nlinarith) h0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Part I, (8.1) and (8.2). This keeps both branches of the minimum. -/
theorem Pair.center (h : Pair L M D) (hc : 1 ≤ C) (hw : 1 ≤ w)
    (hD : D ≤ C*w^2) (hz : 0 < Z) (hR : 0 ≤ R)
    (hm : M.re ≤ C*(R/Z)^2) (hl : L.re ≤ C*‖L‖^2)
    (hL : ‖L‖ ≤ amplitude C / Z) (ha : ‖M-a‖ ≤ C*R/Z^2) :
    ‖L-a‖ ≤ overhead C / Z^2 * (R + min (w^2*R^2) (w*R)) ∧
    L.re ≤ overhead C * min (1/Z^2) (w^2*R^2/Z^2) := by
  have hu := price_ge hc
  have hA := amplitude_ge hc
  obtain ⟨h₁,h₂,h₃⟩ := overhead_bounds hc
  have hb : C ≤ overhead C := by linarith
  obtain ⟨he,hf⟩ := h.coarse hc hw hD hm
  have hh := h.fine hc hw hD (div_nonneg hR hz.le) (norm_nonneg _) hm hl
  have hg : ‖L-M‖ ≤ price C * (w*(R/Z)) * (amplitude C / Z) := hh.trans (by gcongr)
  have ht := norm_sub_le_norm_sub_add_norm_sub L M a
  constructor
  · rcases le_total (w^2*R^2) (w*R) with hs|hs
    · rw [min_eq_left hs]
      calc
        _ ≤ _ := ht
        _ ≤ price C*(w*(R/Z))^2 + C*R/Z^2 := add_le_add he ha
        _ = (price C*(w^2*R^2)+C*R)/Z^2 := by ring
        _ ≤ (overhead C*(w^2*R^2)+overhead C*R)/Z^2 := by
          have hp : price C ≤ overhead C := by linarith
          gcongr
        _ = _ := by ring
    · rw [min_eq_right hs]
      calc
        _ ≤ _ := ht
        _ ≤ _ := add_le_add hg ha
        _ = (price C * amplitude C * (w*R)+C*R)/Z^2 := by ring
        _ ≤ (overhead C*(w*R)+overhead C*R)/Z^2 := by
          have hp : price C * amplitude C ≤ overhead C := by linarith
          gcongr
        _ = _ := by ring
  · rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ overhead C)]
    apply le_min
    · calc
        _ ≤ _ := hl
        _ ≤ C*(amplitude C/Z)^2 := by gcongr
        _ = C*(amplitude C)^2*(1/Z^2) := by ring
        _ ≤ _ := by gcongr
    · calc
        _ ≤ _ := hf
        _ = price C*(w^2*R^2/Z^2) := by ring
        _ ≤ _ := by have hp : price C ≤ overhead C := by linarith
                    gcongr

end LeanLibrary.MarkedLogTransfer
