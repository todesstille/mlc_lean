module

public import LeanLibrary.ComplexDynamics.SymmetricDrift.Charge

/-! SymmetricDrift — Pole. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SymmetricDrift

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

variable {p x σ : ℂ} {t H r : ℝ}

/-- After rotation of the reciprocal variable, compare the simple pole
with one harmonic increment, with either orientation. -/
theorem pole (ht : 0 < t) (hK : 1 ≤ K) (hr : 0 ≤ r)
    (hh : 0 ≤ H) (hs : ‖σ‖ = 1) (hx : t ≤ K * ‖x‖)
    (hp : ‖p-1‖ ≤ K * t * r)
    (hd : ‖x - σ*t‖ ≤ K * (H + t^2*r)) :
    ‖p/x - 1/(σ*t)‖ ≤ K^2 * (H/t^2 + 2*r) := by
  have hk : 0 < K := by linarith
  have hn : ‖σ*(t:ℂ)‖ = t := by rw [norm_mul,hs,Complex.norm_real,Real.norm_of_nonneg ht.le,one_mul]
  have h₀ : 0 < ‖x‖ := pos_of_mul_pos_right (ht.trans_le hx) hk.le
  have hz : σ*(t:ℂ) ≠ 0 := norm_pos_iff.mp (by rwa [hn])
  rw [div_sub_div _ _ (norm_pos_iff.mp h₀) hz,mul_one,norm_div,norm_mul,hn,div_le_iff₀ (by positivity)]
  calc
    _ = ‖(p-1)*(σ*t) - (x-σ*t)‖ := by congr 1;ring
    _ ≤ ‖(p-1)*(σ*t)‖ + ‖x-σ*t‖ := norm_sub_le _ _
    _ ≤ K*t*r*t + K*(H+t^2*r) := by
      rw [norm_mul,hn];exact add_le_add (by gcongr) hd
    _ = (K * (H/t^2+2*r) * t) * t := by field_simp; ring
    _ ≤ (K * (H/t^2+2*r) * t) * (K*‖x‖) := by
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

theorem residual (ht : 0 < t) (hK : 1 ≤ K) {e : ℂ}
    (hx : t ≤ K * ‖x‖) (he : ‖e‖ * ‖x‖^2 ≤ K) :
    ‖e‖ ≤ K^3 / t^2 := by
  have hk : 0 < K := by linarith
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ ‖e‖ * (K * ‖x‖)^2 := by gcongr
    _ = K^2 * (‖e‖ * ‖x‖^2) := by ring
    _ ≤ K^2 * K := by gcongr
    _ = _ := by ring

end LeanLibrary.SymmetricDrift
