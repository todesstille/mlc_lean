module

public import LeanLibrary.ComplexDynamics.ParameterHeight.Defs

public section

namespace LeanLibrary.ParameterHeight

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights

theorem escape_green_lower {c z : ℂ} (ha : 2 ≤ ‖z‖)
    (he : ∀ n : ℕ, (‖z‖/2)^((2:ℕ)^n) ≤ ‖(quadraticMap c)^[n] z‖/2) :
    Real.log (‖z‖/2) ≤ potential c z := by
  -- BEGIN PROOF
  have hd : 2 ≤ (quadraticPoly c).natDegree := by rw [natDegree_quadraticPoly]
  apply ge_of_tendsto (Polynomial.tendsto_greenApprox hd z)
  refine Eventually.of_forall fun n => ?_
  have hpos : 0 < ‖z‖ / 2 := by linarith
  have hpow : (‖z‖ / 2)^((2 : ℕ)^n) ≤ max 1 ‖(quadraticMap c)^[n] z‖ :=
    (he n).trans ((by linarith [norm_nonneg ((quadraticMap c)^[n] z)] :
      ‖(quadraticMap c)^[n] z‖ / 2 ≤ ‖(quadraticMap c)^[n] z‖).trans (le_max_right _ _))
  have hl := Real.log_le_log (pow_pos hpos _) hpow
  rw [Real.log_pow, Nat.cast_pow, Nat.cast_ofNat] at hl
  rw [Polynomial.greenApprox_def, natDegree_quadraticPoly, eval_quadraticPoly_eq_quadraticMap,
    Nat.cast_ofNat, inv_pow, ← div_eq_inv_mul]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact hl
  -- END PROOF

end LeanLibrary.ParameterHeight
