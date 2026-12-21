module

public import LeanLibrary.ComplexDynamics.Satellite.Defs

public section

namespace LeanLibrary.Satellite

open Function Metric Filter Set
open scoped Topology

theorem integral_eq_sum {g : ℂ → ℂ} {q : ℕ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hG : AnalyticOnNhd ℂ (g^[q]) (closedBall c R))
    (S : Finset ℂ) (hin : (S : Set ℂ) ⊆ ball c R)
    (hall : ∀ z ∈ closedBall c R, g^[q] z = z → z ∈ S)
    (hres : ∀ z ∈ S, TauCeti.Contour.residue (fun w => (gap g q w)⁻¹) z =
      (1 - deriv (g^[q]) z)⁻¹) :
    totalIndex g q c R = ∑ z ∈ S, (1 - deriv (g^[q]) z)⁻¹ := by
  -- BEGIN PROOF
  have hmero : MeromorphicOn (fun z => (gap g q z)⁻¹) (closedBall c R) :=
    fun z hz => (gap_analytic (hG z hz)).meromorphicAt.inv
  have hsupport : ∀ z ∈ closedBall c R,
      meromorphicOrderAt (fun w => (gap g q w)⁻¹) z < 0 → z ∈ S := by
    intro z hz horder
    apply hall z hz
    by_contra hfixed
    have hgap : gap g q z ≠ 0 := sub_ne_zero.mpr (fun heq => hfixed heq.symm)
    exact (not_lt_of_ge ((gap_analytic (hG z hz)).fun_inv hgap).meromorphicOrderAt_nonneg)
      horder
  have hIntegral :=
    TauCeti.Contour.classicalResidueTheorem_circle_of_meromorphicOrderAt_neg
      hR S hmero hin hsupport
  have hfactor : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
      Complex.I_ne_zero
  rw [totalIndex, hIntegral, ← mul_assoc, inv_mul_cancel₀ hfactor, one_mul]
  exact Finset.sum_congr rfl hres
  -- END PROOF

end LeanLibrary.Satellite
