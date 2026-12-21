module

public import LeanLibrary.ComplexDynamics.QuadrantMotion.Result

/-! Part I §4. Finite-time containment in the fourth quadrant. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.QuadrantDisks

open Complex Function Set Filter Metric Topology

open scoped ComplexConjugate
variable {a z w : ℂ} {R σ : ℝ} {m : ℕ}

open LeanLibrary.QuadrantMotion

variable {L C K : ℝ}

/-- Only use the Möbius chart off its pole. -/
def region (a : ℂ) (σ L : ℝ) := {z : ℂ | z.im < 0 ∧ L*σ < depth a z}

theorem separation (h : Shape a σ) : ‖a-conj a‖ = 2*σ := by
  have he : a-conj a = -2*I*σ := by
    apply Complex.ext <;> simp [h.im]; ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_ofNat,norm_I,norm_real,
    Real.norm_eq_abs,abs_of_pos h.pos, mul_one]

theorem width (h : Shape a σ) (hz : z ∈ region a σ L) (hl : 0 < L) :
    ‖z-a‖ < 2/L ∧ ‖z-conj a‖ < 2/L := by
  obtain ⟨hi,hd⟩ := hz
  have hn := h.pos.trans_le (sep h hi)
  rw [depth,disk,norm_div] at hd
  have hx := (div_lt_iff₀ hn).mp (show ‖z-a‖/‖z-conj a‖ < 1-L*σ by linarith)
  have he : ‖z-conj a‖ ≤ ‖z-a‖ + 2*σ := by
    rw [← separation h]
    simpa only [sub_add_sub_cancel] using norm_add_le (z-a) (a-conj a)
  have hu : ‖z-conj a‖ < 2/L := by
    rw [lt_div_iff₀ hl]
    apply lt_of_mul_lt_mul_right _ h.pos.le
    linarith
  exact ⟨lt_trans (by nlinarith [mul_pos (mul_pos hl h.pos) hn]) hu,hu⟩

theorem floor_depth (h : Shape a σ) (hz : z ∈ region a σ L) (hl : 0 < L) :
    L*σ^2/4 < -z.im := by
  obtain ⟨hi,hd⟩ := hz
  have hs := h.pos
  have hn := sep h hi
  have hp := hs.trans_le hn
  rw [depth,disk,norm_div] at hd
  have hx := (div_lt_iff₀ hp).mp (show ‖z-a‖/‖z-conj a‖ < 1-L*σ by linarith)
  have hy : L*σ*‖z-conj a‖ < ‖z-conj a‖-‖z-a‖ := by linarith
  have hh : σ ≤ ‖z-conj a‖+‖z-a‖ := by linarith [norm_nonneg (z-a)]
  have he := mul_lt_mul_of_pos_right hy (lt_of_lt_of_le hs hh)
  have hf := mul_le_mul hn hh hs.le (by positivity)
  have hg := mul_le_mul_of_nonneg_left hf (show 0 ≤ L*σ by positivity)
  apply lt_of_mul_lt_mul_left _ hs.le
  linarith [square (z := z) h]

end LeanLibrary.QuadrantDisks
