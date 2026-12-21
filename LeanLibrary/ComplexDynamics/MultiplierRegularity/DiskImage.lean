module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem disk_image {c a : ℂ} {r s K t : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hs : s = ‖2 * a‖ * r) (hk : r^2 ≤ K * s) :
    MapsTo (quadraticMap c) (ball a (t*r))
      (ball (quadraticMap c a) ((t + K*t^2) * s)) := by
  -- BEGIN PROOF
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw ⊢
  let v := w - a
  have heq : quadraticMap c w - quadraticMap c a = 2 * a * v + v ^ (2 : ℕ) := by
    rw [quadraticMap_def, quadraticMap_def]
    dsimp [v]
    ring
  have hv : ‖v‖ < t * r := hw
  rw [heq]
  calc
    ‖2 * a * v + v ^ (2 : ℕ)‖ ≤ ‖2 * a‖ * ‖v‖ + ‖v‖^2 := by
      rw [← norm_mul (2 * a) v, ← Complex.norm_pow v 2]
      exact norm_add_le _ _
    _ < ‖2 * a‖ * (t * r) + (t * r)^2 :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hv.le (norm_nonneg _))
        ((sq_lt_sq₀ (norm_nonneg _) (mul_nonneg ht.le hr.le)).mpr hv)
    _ = t * s + t^2 * r^2 := by rw [hs]; ring
    _ ≤ t * s + t^2 * (K * s) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (sq_nonneg t))
    _ = (t + K * t^2) * s := by ring
  -- END PROOF

end LeanLibrary.MultiplierRegularity
