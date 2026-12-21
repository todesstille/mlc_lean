module

public import LeanLibrary.ComplexDynamics.FatouRange.Defs

public section

namespace LeanLibrary.FatouRange

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.InouShishikura
open LeanLibrary.InouShishikuraDomain LeanLibrary.SchlichtReciprocal
open LeanLibrary.NearParabolicFamily
open LeanLibrary.QuantitativeInverse
open LeanLibrary.ParabolicInfinity
open Dynamics
open LeanLibrary.ParabolicCoordinate
open LeanLibrary.PetalEntry LeanLibrary.CriticalPetal LeanLibrary.CriticalOrbit LeanLibrary.TwistedDomains
open LeanLibrary.CriticalNeighborhood LeanLibrary.AbelContinuation
open LeanLibrary.CriticalFatou
open LeanLibrary.PetalDisks LeanLibrary.AbelDistortion

theorem cover_view {ψ : ℂ → ℂ} {R : ℝ} (hr : 0 < R) (hf : IsSchlicht (rescale ψ 0 R))
    (hd : 1/2 ≤ ‖deriv ψ 0‖)
    (ht : ∀ y : ℂ, ‖y‖ < R/8 → y/((R:ℂ)*deriv ψ 0) ∈ ball (0 : ℂ) (1/4)) :
    ball (ψ 0) (R/8) ⊆ ψ '' ball 0 R := by
  -- BEGIN PROOF
  intro y hy
  rw [mem_ball, dist_eq_norm] at hy
  obtain ⟨u, hu, he⟩ := Complex.ball_one_fourth_subset_image_of_isSchlicht hf (ht (y-ψ 0) hy)
  have hn : (R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hd' : deriv ψ 0 ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiv := (div_left_inj₀ (mul_ne_zero hn hd')).mp he
  change ψ (0 + (R : ℂ)*u) - ψ 0 = y - ψ 0 at hdiv
  rw [zero_add] at hdiv
  have he' : ψ ((R : ℂ)*u) = y := by
    simp only [sub_eq_add_neg] at hdiv
    exact add_right_cancel hdiv
  refine ⟨(R : ℂ)*u, ?_, he'⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  simpa only [mul_one] using mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hr
  -- END PROOF

end LeanLibrary.FatouRange
