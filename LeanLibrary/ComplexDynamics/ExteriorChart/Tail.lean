module

public import LeanLibrary.ComplexDynamics.ExteriorChart.Normal

/-! Regular part of the reciprocal of a schlicht map. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorChart

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain

variable {f g φ h : ℂ → ℂ} {z w t u : ℂ} {r R : ℝ}

open LeanLibrary.SchlichtReciprocal

/-- The holomorphic part of 1/f(t) after subtracting the pole at zero. -/
def tail (f : ℂ → ℂ) : ℂ → ℂ := dslope (ratio f) 0

theorem tail_analytic (hf : IsSchlicht f) : AnalyticOnNhd ℂ (tail f) (ball 0 1) :=
  ((Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr
    (ratio_holomorphic hf (fun _ hz => slope_nonzero hf hz)).1).analyticOnNhd isOpen_ball

theorem tail_eq (hf : IsSchlicht f) (ht : t ≠ 0) : tail f t = (f t)⁻¹ - t⁻¹ := by
  rw [tail, dslope_of_ne _ ht, slope_def_field, (ratio_holomorphic hf
    (fun _ hz => slope_nonzero hf hz)).2, ratio_formula hf ht, sub_zero]
  field_simp

theorem slope_jet (hf : IsSchlicht f) :
    deriv (dslope f 0) 0 = iteratedDeriv 2 f 0 / 2 := by
  let d := dslope f 0
  have ha : AnalyticOnNhd ℂ d (ball 0 1) :=
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr
      hf.differentiableOn).analyticOnNhd isOpen_ball
  have he : f = fun z => z * d z := by
    funext z
    simpa [d, hf.map_zero] using (sub_smul_dslope f 0 z).symm
  have he' : deriv f =ᶠ[𝓝 0] fun z => d z + z * deriv d z := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with z hz
    conv => lhs;rw [he]
    simpa using! ((hasDerivAt_id' z).mul (ha z hz).differentiableAt.hasDerivAt).deriv
  have ho := ha 0 (mem_ball_self zero_lt_one)
  change deriv d 0 = iteratedDeriv (1+1) f 0 / 2
  rw [iteratedDeriv_succ, iteratedDeriv_one, he'.deriv_eq]
  erw [(ho.differentiableAt.hasDerivAt.add ((hasDerivAt_id' _).mul
      ho.deriv.differentiableAt.hasDerivAt)).deriv]
  ring

theorem tail_zero (hf : IsSchlicht f) : tail f 0 = -(iteratedDeriv 2 f 0 / 2) := by
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr
    hf.differentiableOn
  have ht := (hd.differentiableAt (ball_mem_nhds _ zero_lt_one)).hasDerivAt.inv
    (slope_nonzero hf (mem_ball_self zero_lt_one))
  rw [tail,dslope_same]
  change deriv ((dslope f 0)⁻¹) 0 = _
  rw [ht.deriv, dslope_same, hf.deriv_zero, one_pow, div_one, slope_jet hf]

theorem tail_at_origin (hf : IsSchlicht f) : ‖tail f 0‖ ≤ 2 := by
  rw [tail_zero hf, norm_neg]
  exact norm_iteratedDeriv_two_zero_div_two_le_two hf

theorem tail_deriv (hf : IsSchlicht f) (ht : ‖t‖ < 1) (hn : t ≠ 0) :
    deriv (tail f) t * t^2 = 1 - Golusin.quotient f 0 t := by
  have ht' := mem_ball_zero_iff.mpr ht
  have hd := hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds ht')
  have hn' : f t ≠ 0 := hf.map_zero ▸ hf.injOn.ne ht' (mem_ball_self zero_lt_one) hn
  have h : tail f =ᶠ[𝓝 t] fun u => (f u)⁻¹ - u⁻¹ := by
    filter_upwards [eventually_ne_nhds hn] with u hu using tail_eq hf hu
  rw [h.deriv_eq, Golusin.quotient, hf.deriv_zero, hf.map_zero, sub_zero, sub_zero]
  erw [((hd.hasDerivAt.inv hn').sub ((hasDerivAt_id' t).inv hn)).deriv]
  field_simp
  ring

theorem log_cost_upper (h : ‖t‖^2 < 1) :
    Golusin.cost t 1 ≤ ‖t‖^2 / (1 - ‖t‖^2) := by
  have hp := sub_pos.mpr h
  simp only [Golusin.cost, one_pow, div_one, ← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans_eq ?_
  field_simp
  ring

theorem quotient_error (hf : IsSchlicht f) (h : ‖t‖^2 ≤ 1/2) (hn : t ≠ 0) :
    ‖1 - Golusin.quotient f 0 t‖ ≤ ‖t‖^2 / (1 - ‖t‖^2)^2 := by
  have ht : ‖t‖ < 1 := by nlinarith
  obtain ⟨L,he,hL⟩ := Golusin.center (hf.differentiableOn.analyticOnNhd isOpen_ball)
    hf.injOn ht hn
  have hp : 0 < 1 - ‖t‖^2 := by linarith
  have hb := hL.trans (log_cost_upper (by linarith))
  have hl := hb.trans ((div_le_one hp).mpr (by linarith))
  rw [← he,norm_sub_rev]
  calc
    ‖exp L - 1‖ ≤ ‖exp L - 1 - L‖ + ‖L‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖L‖^2 + ‖L‖ := add_le_add_left (norm_exp_sub_one_sub_id_le hl) _
    _ ≤ (‖t‖^2 / (1 - ‖t‖^2))^2 + ‖t‖^2 / (1 - ‖t‖^2) := by gcongr
    _ = _ := by field_simp; ring

theorem tail_deriv_bound (hf : IsSchlicht f) (hr : 0 < r) (hr' : r^2 ≤ 1/2)
    (ht : ‖t‖ ≤ r) : ‖deriv (tail f) t‖ ≤ 1 / (1-r^2)^2 := by
  have hr1 : r < 1 := by nlinarith
  have h (u : ℂ) (hu : ‖u‖ ≤ r) (hn : u ≠ 0) : ‖deriv (tail f) u‖ ≤ 1 / (1-r^2)^2 := by
    have hu' := (sq_le_sq₀ (norm_nonneg u) hr.le).mpr hu
    have hb := quotient_error hf (hu'.trans hr') hn
    rw [← tail_deriv hf (hu.trans_lt hr1) hn, norm_mul, norm_pow] at hb
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hn) 2)
    refine hb.trans ?_
    rw [div_mul_eq_mul_div, one_mul]
    have : 0 < 1 - r^2 := by linarith
    gcongr
  by_cases hn : t = 0
  · subst t
    have h0 := ((tail_analytic hf).deriv 0 (mem_ball_self zero_lt_one)).continuousAt.norm
    apply le_of_tendsto (h0.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0:ℂ) hr)]
      with u hn hu
    exact h u (mem_ball_zero_iff.mp hu).le hn
  · exact h t ht hn

theorem tail_variation (hf : IsSchlicht f) (hr : 0 < r) (hr' : r^2 ≤ 1/2)
    (ht : ‖t‖ ≤ r) : ‖tail f t - tail f 0‖ ≤ ‖t‖ / (1-r^2)^2 := by
  have hr1 : r < 1 := by nlinarith
  have h := (convex_closedBall (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (tail_analytic hf _ (closedBall_subset_ball hr1 hz)).differentiableAt)
    (fun z hz => tail_deriv_bound hf hr hr' (mem_closedBall_zero_iff.mp hz))
    (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.mpr ht)
  simpa only [sub_zero, div_mul_eq_mul_div, one_mul] using h

end LeanLibrary.ExteriorChart
