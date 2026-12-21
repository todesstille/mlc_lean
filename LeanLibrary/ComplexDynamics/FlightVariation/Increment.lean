module

public import LeanLibrary.ComplexDynamics.FlightVariation.Weight

/-! FlightVariation — Increment. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightVariation

open Complex Function Set Filter Metric Topology
open LeanLibrary.RealPassage

variable {i j k n m : ℕ} {c w d z : ℂ} {B R ε : ℝ}

theorem distortion (hn : 0 < n) (hx : -(1:ℝ)/4 ≤ flight n k) :
    ‖(drift n k : ℂ)^2 / drift n (k+1)‖ ≤ 2*drift n k := by
  have hp := pos hn k
  have hq := pos hn (k+1)
  rw [norm_div,norm_pow,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hp,abs_of_pos hq,div_le_iff₀ hq,drift_step]
  rw [show 2*drift n k * (drift n k * (1+2*flight n k+drift n k)) =
    drift n k ^ 2 * (2*(1+2*flight n k+drift n k)) by ring]
  exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)

theorem one_step (hn : 0 < n) (hx : -(1:ℝ)/4 ≤ flight n k) (hR : 1 ≤ R)
    (hu : ‖change n c w k‖ ≤ R) :
    ‖change n c w (k+1) - change n c w k - ((weight n (k+1):ℂ)-weight n k)*driver n c‖ ≤
      4*R^2*drift n k := by
  have hp := pos hn k
  rw [variation hn,force hn,add_sub_cancel_left,norm_mul]
  have hb : ‖change n c w k ^ 2 - change n c w k‖ ≤ 2 * R^2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow]
    nlinarith [norm_nonneg (change n c w k)]
  calc
    _ ≤ 2 * drift n k * (2 * R^2) := mul_le_mul (distortion hn hx) hb (by positivity)
      (by positivity)
    _ = _ := by ring

theorem difference_step (hn : 0 < n) (hx : -(1:ℝ)/4 ≤ flight n k) (hR : 1 ≤ R)
    (hu : ‖change n c w k‖ ≤ R) (hv : ‖change n d z k‖ ≤ R) :
    ‖(change n c w (k+1)-change n d z (k+1)) - (change n c w k-change n d z k) -
      ((weight n (k+1):ℂ)-weight n k)*(driver n c-driver n d)‖ ≤
      6*R*drift n k*‖change n c w k-change n d z k‖ := by
  rw [sub_sub_sub_comm,mul_sub,variation hn,variation hn,force hn,force hn,
    add_sub_add_comm,add_sub_cancel_left,← mul_sub]
  rw [show (change n c w k ^ 2 - change n c w k) - (change n d z k ^ 2 - change n d z k) =
    (change n c w k + change n d z k - 1) * (change n c w k - change n d z k) by ring,
    ← mul_assoc,norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [norm_mul]
  have hb : ‖change n c w k + change n d z k - 1‖ ≤ 3*R := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [norm_add_le (change n c w k) (change n d z k)]
  have hp := pos hn k
  exact (mul_le_mul (distortion hn hx) hb (by positivity) (by positivity)).trans (by ring_nf;exact le_rfl)

end LeanLibrary.FlightVariation
