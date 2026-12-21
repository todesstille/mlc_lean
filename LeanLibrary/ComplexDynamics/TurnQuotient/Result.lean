module

public import LeanLibrary.ComplexDynamics.TurnQuotient.Ratio

/-! TurnQuotient — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TurnQuotient

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.LogarithmicRotation
variable {s z a b : ℂ}

def detune (e : ℂ) (k : ℕ) (s : ℂ) := e / ((k:ℂ)-s)

/-- A signed perturbation after one full turn. -/
structure Resonance (k : ℕ) (a s : ℂ) : Prop where
  pos : 0 < k
  ne : a ≠ 0
  small : ‖a‖ ≤ 3/4
  speed : k * ‖a‖ ≤ 3/2
  period : turn a ^ k = turn (s*a)

variable {e : ℂ}

theorem resonance (he : e = 1 ∨ e = -1) (hk : 2 ≤ k) (hs : 3*‖s‖ ≤ k) :
    Resonance k (detune e k s) s := by
  have he' : ‖e‖ = 1 := by rcases he with rfl|rfl <;> simp
  have hf : turn e = 1 := by
    have hh : turn 1 = 1 := by
      unfold turn kappa
      rw [mul_one,Complex.exp_two_pi_mul_I]
    rcases he with rfl|rfl
    · exact hh
    rw [minus_turn,hh,inv_one]
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl := norm_sub_norm_le (k:ℂ) s
  rw [Complex.norm_natCast] at hl
  have hd : 0 < ‖(k:ℂ)-s‖ := by linarith
  have hv : k * ‖detune e k s‖ ≤ 3/2 := by
    rw [detune,norm_div,he',← mul_div_assoc,div_le_iff₀ hd];linarith
  refine ⟨by omega,div_ne_zero (norm_pos_iff.mp (by rw [he'];norm_num)) (norm_pos_iff.mp hd),
    ?_,hv,?_⟩
  · nlinarith [norm_nonneg (detune e k s)]
  rw [← powers,show (k:ℂ) * detune e k s = e+s*detune e k s by
    unfold detune;have := norm_pos_iff.mp hd;field_simp;ring,add_turn,hf,one_mul]

theorem Resonance.rate (h : Resonance k a s) : ‖a‖ ≤ 2*(k:ℝ)⁻¹ := by
  have : 0 < k := h.pos
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith [h.speed]

end LeanLibrary.TurnQuotient
