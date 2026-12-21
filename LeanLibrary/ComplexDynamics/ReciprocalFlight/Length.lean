module

public import LeanLibrary.ComplexDynamics.ReciprocalFlight.Bounds

/-! ReciprocalFlight — Length. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ReciprocalFlight

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

open LeanLibrary.NearParabolicFamily LeanLibrary.ParabolicInfinity
open LeanLibrary.QuantitativeInverse
variable {f : ℂ → ℂ} {z : ℂ}

open LeanLibrary.InfinityJet

open LeanLibrary.LogarithmicRotation LeanLibrary.TurnQuotient
open LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow LeanLibrary.SymmetricDrift
variable {a s y : ℂ}

def Long (B D : ℝ) (k : ℕ) := 1000000*B^6*D ≤ k

theorem long_time (B D : ℝ) : ∀ᶠ k in atTop, Long B D k :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop _)

variable {e : ℂ}

theorem Long.window (ht : Long B D k) (b : Level B K D)
    (he : e = 1 ∨ e = -1) (hs : ‖s+2*D‖ ≤ D/4) :
    Window D B k (detune e k s) s := by
  have hh := one_le_pow₀ (n := 6) b.ctrl.bound
  have hd := b.enough.unit
  unfold Long at ht
  have hl : 1000*B^6*D ≤ k := by nlinarith
  have hk : (2:ℝ) ≤ k := by nlinarith
  refine ⟨resonance he (by exact_mod_cast hk) ?_,b.ctrl,hd,hs,hl⟩
  have hr := norm_le_norm_sub_add s (-(2*D:ℂ))
  rw [sub_neg_eq_add,norm_neg,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by linarith),
    Complex.norm_ofNat] at hr
  nlinarith

theorem Long.accuracy (ht : Long B D k) (h : Window D B k a s) :
    24*B^3*D^2*(k:ℝ)⁻¹ ≤ D/8192 ∧ ‖turn a ^ k - 1‖ ≤ 1/8192 := by
  have hb := h.ctrl.bound
  have hd := h.deep
  have hk := h.rot.pos
  have hh : B^3 ≤ B^6 := pow_le_pow_right₀ hb (by decide)
  have he : B ≤ B^6 := by simpa using pow_le_pow_right₀ hb (show 1 ≤ 6 by decide)
  have hh₁ := one_le_pow₀ (n := 6) hb
  unfold Long at ht
  constructor
  · rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
    have hi := mul_le_mul_of_nonneg_right ht (show 0 ≤ D by linarith)
    have hj := mul_le_mul_of_nonneg_right hh (sq_nonneg D)
    linarith [mul_nonneg (show 0 ≤ B^6 by linarith) (sq_nonneg D)]
  rw [h.rot.period]
  have hs : ‖s*a‖ ≤ 3*D*‖a‖ := by rw [norm_mul];gcongr;exact h.shift_norm
  refine (h.ctrl.small (show ‖s*a‖ ≤ 2 by linarith [h.small])).trans ?_
  have h₀ : 0 ≤ B := by linarith
  have h₁ : 0 < D := by linarith
  refine (mul_le_mul_of_nonneg_right (hs.trans
    (mul_le_mul_of_nonneg_left h.rot.rate (by positivity))) h₀).trans ?_
  rw [show 3*D*(2*(k:ℝ)⁻¹)*B = (6*B*D)/k by ring,div_le_iff₀ (by positivity)]
  nlinarith

end LeanLibrary.ReciprocalFlight
