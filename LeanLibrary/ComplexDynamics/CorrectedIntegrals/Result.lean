module

public import LeanLibrary.ComplexDynamics.CorrectedIntegrals.Trace

/-! CorrectedIntegrals — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.CorrectedIntegrals

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
variable {a b d l x y R K : ℝ} {S V W : ℝ → ℂ} {g : ℝ → ℝ} {v : ℂ}

/-- Repeated bisection telescopes the controlling increments exactly. -/
theorem refine_bound (n : ℕ) (h : Data S V W v g R a b) (hk : ∀ x ∈ Icc a b, ‖W x‖ ≤ K) :
    ‖corrected S V W v a b‖ ≤ (g b-g a)*(R+K*(b-a)*(1/2)^n) := by
  induction n generalizing a b with
  | zero => simpa only [pow_zero,mul_one] using crude h hk
  | succ n ih =>
    let x := (a+b)/2
    have hx : x ∈ Icc a b := ⟨by unfold x;linarith [h.ord],by unfold x;linarith [h.ord]⟩
    have hl : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
    have hr := Icc_subset_Icc hx.1 (le_refl b)
    have h₁ := ih (h.restrict hx.1 hl) (fun t ht => hk t (hl ht))
    have h₂ := ih (h.restrict hx.2 hr) (fun t ht => hk t (hr ht))
    rw [← join h.trace h.speed v V hx]
    refine (norm_add_le ..).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    rw [pow_succ]
    unfold x
    ring

theorem estimate (h : Data S V W v g R a b) :
    ‖corrected S V W v a b‖ ≤ (g b-g a)*R := by
  obtain ⟨k,hk⟩ := isCompact_Icc.exists_bound_of_continuousOn h.speed
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he := ((hp.const_mul (k*(b-a))).const_add R).const_mul (g b-g a)
  rw [mul_zero,add_zero] at he
  exact le_of_tendsto_of_tendsto tendsto_const_nhds he
    (Eventually.of_forall (fun n => refine_bound n h hk))

/-- The extra cut can be bounded directly, without controlling variation
of the trace there. -/
theorem closing (h : a ≤ b) (hs : ∀ x ∈ Icc a b, ‖S x‖ ≤ K)
    (hv : ∀ x ∈ Icc a b, dist (V x) v ≤ R) (hw : ∀ x ∈ Icc a b, ‖W x‖*(b-a) ≤ R) :
    ‖corrected S V W v a b‖ ≤ 3*K*R := by
  have ha := left_mem_Icc.mpr h
  have hb := right_mem_Icc.mpr h
  have hk := (norm_nonneg _).trans (hs _ ha)
  have hr := dist_nonneg.trans (hv _ ha)
  have h₁ (x) (hx : x ∈ Icc a b) : ‖S x*(V x-v)‖ ≤ K*R := by
    rw [norm_mul,← dist_eq_norm]
    exact mul_le_mul (hs _ hx) (hv _ hx) dist_nonneg hk
  have h₂ : ‖∫ x in a..b, S x*W x‖ ≤ K*R := by
    rcases h.eq_or_lt with rfl|hlt
    · simpa only [intervalIntegral.integral_same,norm_zero] using mul_nonneg hk hr
    have hp := sub_pos.mpr hlt
    have ht := intervalIntegral.norm_integral_le_of_norm_le_const
      (a:=a) (b:=b) (C := K*R/(b-a)) (f:=fun x => S x*W x) (by
        rw [uIoc_of_le h]
        intro x hx
        have hx' := Ioc_subset_Icc_self hx
        rw [le_div_iff₀ hp,norm_mul,mul_assoc]
        exact mul_le_mul (hs x hx') (hw x hx') (mul_nonneg (norm_nonneg _) hp.le) hk)
    rwa [abs_of_pos hp,div_mul_cancel₀ _ hp.ne'] at ht
  unfold corrected
  refine (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add h₂ (h₁ _ hb))) (h₁ _ ha)).trans (le_of_eq ?_))
  ring

end LeanLibrary.CorrectedIntegrals
