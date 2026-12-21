module

public import LeanLibrary.ComplexDynamics.ExteriorStep.Bounds

/-! Univalence and distortion on the two nested half-planes. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorStep

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain LeanLibrary.ExteriorChart

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

variable {e : ℂ} {s : ℝ}

/-- The two orientations used for the critical value 27. -/
structure Direction (e : ℂ) : Prop where
  unit : ‖e‖ = 1
  lo : 0.866 ≤ e.re
  hi : e.re ≤ 0.867

theorem projection_convex (e : ℂ) (s : ℝ) :
    Convex ℝ {z : ℂ | s ≤ (z * conj e).re} := by
  intro z hz w hw a b ha hb he
  change s ≤ (z * conj e).re at hz
  change s ≤ (w * conj e).re at hw
  change s ≤ ((a • z + b • w) * conj e).re
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,add_re,smul_re,smul_re]
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hz ha, mul_le_mul_of_nonneg_left hw hb,
    congrArg (fun r => r*s) he]

theorem model_inj (hu : ‖e‖ = 1) :
    InjOn Q {z : ℂ | 9.91 ≤ (z * conj e).re} := by
  let S := {z : ℂ | 9.91 ≤ (z * conj e).re}
  have h (u) (hu' : u ∈ S) : 9.91 ≤ ‖u‖ :=
    le_trans hu' (proj_norm e hu u)
  have hd (u) (hu' : u ∈ S) :
      HasDerivAt (fun z => z - Q z) (1 - deriv Q u) u :=
    (hasDerivAt_id' u).sub (Q_analytic
      (show 1 < ‖u‖ by linarith [h u hu'])).differentiableAt.hasDerivAt
  intro z hz w hw he
  have hh := (projection_convex e 9.91).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hd u hu).differentiableAt) (fun u hu => by
      rw [(hd u hu).deriv]
      exact (outer_model (h u hu)).1) hw hz
  rw [he, sub_sub_sub_cancel_right] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (z-w)]))

theorem F_inj (h : Represents f φ) (he : Direction e) :
    InjOn (F f) {z : ℂ | 12.5 ≤ (z * conj e).re} := by
  intro z hz w hw heq
  have hz' : 12.5 ≤ ‖z‖ := le_trans hz (proj_norm e he.unit z)
  have hw' : 12.5 ≤ ‖w‖ := le_trans hw (proj_norm e he.unit w)
  rw [normal_form h hz',normal_form h hw'] at heq
  exact source_inj h.normal hz' hw' (model_inj he.unit
    (half_near h.normal he.unit he.hi hz).le (half_near h.normal he.unit he.hi hw).le heq)

theorem F_deep_deriv (h : Represents f φ) (he : Direction e)
    (hz : 23.38 ≤ (z * conj e).re) : ‖1 - deriv (F f) z‖ ≤ 0.16 := by
  have hn := hz.trans (proj_norm e he.unit z)
  have hc := (half_far h.normal he.unit he.hi hz).le.trans (proj_norm e he.unit _)
  have hv := (inner_model hc).1
  have hk := source_deriv_bound h.normal hn
  have hb : ‖deriv Q (source φ z)‖ ≤ 1.156 := by
    have := norm_le_norm_sub_add (deriv Q (source φ z)) 1
    rw [norm_one, norm_sub_rev] at this
    linarith
  rw [F_deriv h (by linarith), show 1 - deriv Q (source φ z) * deriv (source φ) z =
    (1 - deriv Q (source φ z)) - deriv Q (source φ z) * (deriv (source φ) z - 1) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add hv (mul_le_mul hb hk (norm_nonneg _) (by norm_num))).trans (by norm_num)

end LeanLibrary.ExteriorStep
