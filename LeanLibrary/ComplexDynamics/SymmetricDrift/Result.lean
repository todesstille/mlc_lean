module

public import LeanLibrary.ComplexDynamics.SymmetricDrift.Primitive

/-! SymmetricDrift — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SymmetricDrift

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

variable {p x c e : ℂ}

/-- One step of the drift estimate. The phase p will be the square
of the next power of the multiplier. -/
theorem one_step (hD : 1 ≤ D) (hK : 1 ≤ K) (hi : i < k)
    (hc : ‖c‖ ≤ K)
    (hx : D+(arm k i:ℝ) ≤ K * ‖x‖)
    (hp : ‖p-1‖ ≤ K * (D+(arm k i:ℝ)) * (k:ℝ)⁻¹)
    (hd : ‖x - side k i * ((D+(arm k i:ℝ) : ℝ) : ℂ)‖ ≤
      K * (D + harm D (arm k i) + (D+(arm k i:ℝ))^2*(k:ℝ)⁻¹))
    (he : ‖e‖ * ‖x‖^2 ≤ K) :
    ‖c * (p/x - (primitive D k (i+1)-primitive D k i)) + e‖ ≤
      (3*K^3+2*K) * charge D k i := by
  let j := arm k i
  let t : ℝ := D+j
  have hh : 1 ≤ D+harm D j := hD.trans (le_add_of_nonneg_right (harm_pos hD j))
  have hk : 0 < K := by linarith
  have ht : 0 < t := by unfold t;linarith
  have h₁ := pole ht hK (by positivity) (show 0 ≤ D+harm D j by linarith)
    (side_norm k i) hx hp hd
  have h₂ := primitive_step hD hi
  have h₃ := arm_charge hD k i
  have h₄ := residual ht hK hx he
  have ha : ‖p/x - (primitive D k (i+1)-primitive D k i)‖ ≤ (2*K^2+2) * charge D k i := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (1/(side k i * (t:ℂ))) _).trans ?_
    have hb : (D+harm D j)/t^2 = rem D (arm k i) := rfl
    rw [hb] at h₁
    refine (add_le_add h₁ h₂).trans ?_
    have hg := rem_pos hD (arm k i)
    nlinarith [mul_le_mul_of_nonneg_left h₃ (sq_nonneg K),
      mul_nonneg (sq_nonneg K) hg]
  have hb : ‖e‖ ≤ K^3 * charge D k i := by
    rw [div_eq_mul_one_div] at h₄
    refine h₄.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hg : rem D j ≤ charge D k i :=
      (le_add_of_nonneg_right (by positivity)).trans h₃
    exact (div_le_div_of_nonneg_right hh (sq_nonneg t)).trans hg
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul hc ha (norm_nonneg _) hk.le) hb).trans ?_
  exact le_of_eq (by ring)

end LeanLibrary.SymmetricDrift
