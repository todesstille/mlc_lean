module

public import LeanLibrary.ComplexDynamics.SheetEscape.Drift

/-! Selection of the small quadratic inverse on the primary sheet. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetEscape

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingWedge LeanLibrary.CriticalInverse
open LeanLibrary.ExteriorBranch LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ} {S : Set ℂ}

theorem signed_positive (hu : u ∈ X) (hr : 0 < u.re) : 0 < (signedRoot u).re := by
  have hh : u.im * (factor u).im ≤ 0 := by
    have he : factor u = 27/4 + (u^2)⁻¹ := by rw [factor,project,div_eq_mul_inv (-4)];ring
    rw [he,add_im,inv_im]
    norm_num
    rw [← mul_div_assoc]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    rw [sq,mul_im]
    linarith [mul_nonneg hr.le (sq_nonneg u.im)]
  have hs := (Complex.sqrt_re_pos_iff _).mpr (factor_slit hu)
  have he := congrArg Complex.im (Complex.sq_sqrt (factor u))
  rw [← he,sq,mul_im] at hh
  have hi : u.im * (Complex.sqrt (factor u)).im ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hs
    linarith
  rw [signedRoot,mul_re]
  exact sub_pos.mpr (hi.trans_lt (mul_pos hr hs))

theorem small_preQ (hu : u ∈ X) (hr : 0 < u.re) : ‖preQ u‖ ≤ 2*‖u‖^2 := by
  have hh : 1 ≤ ‖signedRoot u + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [add_re,one_re]; linarith [signed_positive hu hr]
  have he : preQ u * (signedRoot u + 1) = 2*u^2 := by
    rw [preQ,mul_assoc,mul_comm (signedRoot u - 1),← sq_sub_sq,signedRoot_sq hu]
    ring
  have hd := congrArg norm he
  rw [norm_mul,norm_mul,norm_pow,norm_ofNat] at hd
  rw [← hd]
  exact le_mul_of_one_le_right (norm_nonneg _) hh

theorem quad_estimate (hu : u ∈ X) (hb : 34 ≤ ‖project (stepQ u)‖) :
    ‖project u - project (stepQ u) - 10‖ ≤ 5 := by
  have hd : 27 ≤ ‖project (stepQ u) - 6.75‖ := by
    have he := norm_sub_norm_le (project (stepQ u)) (6.75:ℂ)
    norm_num at he; linarith
  rw [← projectedQ hu,ExteriorStep.quad_eq (by linarith : 6.75 < ‖project (stepQ u)‖),
    ExteriorStep.quad]
  rw [show ∀ z : ℂ, z + 6.75 + 45.5625 / (z - 6.75) - z - 10 =
      45.5625 / (z - 6.75) - 3.25 from fun _ => by ring]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_div]
  norm_num
  have hx := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 45.5625)
    (by norm_num : (0:ℝ) < 27) hd
  linarith

theorem quad_drift (hu : u ∈ X) (hh : 266 ≤ ‖project u‖) :
    ‖project u - project (stepQ u) - 10‖ ≤ 5 := by
  obtain ⟨hr,hs⟩ := primary_end hu hh
  have hb : 133 ≤ ‖project (stepQ u)‖ := by
    rw [project_norm,le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (stepQ_ne hu))),
      ← norm_pow,stepQ,Complex.sq_sqrt]
    linarith [small_preQ hu hr]
  exact quad_estimate hu (by linarith)

end LeanLibrary.SheetEscape
