module

public import LeanLibrary.ComplexDynamics.Surgery.Result

/-! Positive charts have nonnegative Jacobian at every point of differentiability. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

theorem slit_of_close (hz : ‖z-1‖ < 1) : z ∈ slitPlane := by
  have hh := abs_re_le_norm (z-1)
  simp only [sub_re,one_re] at hh
  exact mem_slitPlane_iff.mpr (Or.inl (by linarith [(abs_lt.mp (hh.trans_lt hz)).1]))

theorem log_rigid {X : Type*} [TopologicalSpace X] {S : Set X} {f g : X → ℂ}
    (hs : IsPreconnected S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (he : ∀ t ∈ S, Complex.exp (f t) = Complex.exp (g t))
    {t : X} (ht : t ∈ S) (he' : f t = g t) : EqOn f g S :=
  Complex.isCoveringMap_exp.eqOn_of_comp_eqOn hs hf hg
    (fun z hz => Subtype.ext (he z hz)) ht he'

theorem no_reverse_log (hr : 0 < r)
    (hc : ContinuousOn l (ball x r \ {x}))
    (he : ∀ z ∈ ball x r \ {x}, Complex.exp (l z) = conj (z-x)/(z-x)) : False := by
  let w (t : ℝ) := x + (r/2:ℝ) * Complex.exp (t * I)
  have hw (t) : w t - x = (r/2:ℝ) * Complex.exp (t * I) := add_sub_cancel_left _ _
  have hn (t) : ‖w t - x‖ = r/2 := by
    rw [hw,norm_mul,norm_exp_ofReal_mul_I,mul_one,norm_real,Real.norm_of_nonneg (by positivity)]
  have hs : MapsTo w univ (ball x r \ {x}) := by
    intro t _
    refine ⟨mem_ball.mpr (by rw [dist_eq_norm,hn]; linarith),fun h => ?_⟩
    have := hn t
    rw [show w t = x from h,sub_self,norm_zero] at this
    linarith
  have hj : Continuous w := by unfold w; fun_prop
  have h0 : Complex.exp (l (w 0)) = 1 := by
    rw [he _ (hs (mem_univ _)),hw]
    simp only [ofReal_zero,zero_mul,Complex.exp_zero,mul_one,conj_ofReal]
    exact div_self (by exact_mod_cast (half_pos hr).ne')
  have hh : EqOn (l ∘ w) (fun t : ℝ => l (w 0) + (-(t * I) - t * I)) univ := by
    refine log_rigid isPreconnected_univ (hc.comp hj.continuousOn hs)
      (by fun_prop) (fun t _ => ?_) (mem_univ 0) (by simp)
    rw [comp_apply,he _ (hs (mem_univ _)),hw,map_mul,conj_ofReal,← exp_conj,
      map_mul,conj_ofReal,conj_I,mul_neg,Complex.exp_add,h0,one_mul,Complex.exp_sub]
    exact mul_div_mul_left _ _ (by exact_mod_cast (half_pos hr).ne')
  have hp := hh (mem_univ (2 * Real.pi))
  have hper : w (2 * Real.pi) = w 0 := by simp [w,Complex.exp_two_pi_mul_I]
  simp only [comp_apply,hper,left_eq_add,ofReal_mul,ofReal_ofNat] at hp
  have hp' := congrArg Complex.im hp
  simp at hp'
  linarith [Real.pi_pos]

theorem direct_order (hc : Continuous f) (ho : DirectAt f {x} x)
    (hd : HasFDerivAt f (wirtingerPartsCLM a b) x) : ‖b‖ ≤ ‖a‖ := by
  by_contra! h
  have hb := (norm_nonneg _).trans_lt h
  have hn := norm_pos_iff.mp hb
  obtain ⟨U,l,hu,hx,hl,he⟩ := ho
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hu.mem_nhds (hx rfl))
    (hd.isLittleO.bound (show 0 < (‖b‖-‖a‖)/2 by linarith)))
  let E (z : ℂ) := (f z - f x)/(conj (z-x) * b)
  let S := ball x r \ {x}
  have hz (z) (h : z ∈ S) : z - x ≠ 0 := sub_ne_zero.mpr h.2
  have hn' (z) (h : z ∈ S) : conj (z-x)*b ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr (hz _ h)) hn
  have hsl (z) (h' : z ∈ S) : E z ∈ slitPlane := by
    have hh := (hs h'.1).2
    simp only [mem_ofPred_eq,wirtingerPartsCLM_apply,smul_eq_mul,← sub_sub] at hh
    rw [sub_right_comm] at hh
    apply slit_of_close
    rw [show E z - 1 = (f z - f x - conj (z-x)*b)/(conj (z-x)*b) by
      rw [sub_div,div_self (hn' _ h')],norm_div,div_lt_iff₀ (norm_pos_iff.mpr (hn' _ h')),
      one_mul,norm_mul,Complex.norm_conj]
    have hi := norm_sub_le (f z - f x - ((z-x)*a + conj (z-x)*b)) (-((z-x)*a))
    rw [sub_neg_eq_add,add_comm ((z-x)*a),← sub_sub,sub_add_cancel,norm_neg,norm_mul] at hi
    nlinarith only [hi,hh,mul_pos (sub_pos.mpr h) (norm_pos_iff.mpr (hz z h'))]
  have hE : ContinuousOn E S :=
    (hc.continuousOn.sub continuousOn_const).div (by fun_prop) hn'
  refine no_reverse_log (l:=fun z => l z - Complex.log (E z) - Complex.log b) hr
    (((hl.mono (show S ⊆ U ∩ {x}ᶜ from fun _ hz => ⟨(hs hz.1).1,hz.2⟩)).sub
      (hE.clog hsl)).sub continuousOn_const) ?_
  intro z h'
  rw [Complex.exp_sub,Complex.exp_sub,he z ⟨(hs h'.1).1,h'.2⟩,
    Complex.exp_log (slitPlane_ne_zero (hsl z h')),Complex.exp_log hn]
  have hne : f z - f x ≠ 0 := fun h => (slitPlane_ne_zero (hsl z h')) (by simp [E,h])
  have hxz := hz z h'
  have hnz := (map_ne_zero (starRingEnd ℂ)).mpr hxz
  unfold E
  field_simp

theorem operator_first (f : ℂ → ℂ) (z : ℂ) : ‖first f z‖ ≤ ‖fderiv ℝ f z‖ := by
  let D := fderiv ℝ f z
  have ha := D.le_opNorm 1
  have hb := D.le_opNorm I
  simp only [norm_one,norm_I,mul_one] at ha hb
  rw [first,wirtingerDeriv_apply,norm_smul]
  simp only [smul_eq_mul,mul_one,norm_inv,norm_ofNat]
  have hc := norm_sub_le (D 1) (I * D I)
  rw [norm_mul,norm_I,one_mul] at hc
  change (2:ℝ)⁻¹ * ‖D 1 - I * D I‖ ≤ ‖D‖
  linarith

theorem order_gap {A B : ℝ} (ha : 0 ≤ A) (ho : B ≤ A) (hc : 1 ≤ C)
    (h : A^2 ≤ C * (A^2-B^2)) : B ≤ (1-(2*C)⁻¹) * A := by
  have hC : 0 < C := by linarith
  by_cases hn : A = 0
  · simpa [hn] using ho
  have hh : A^2 ≤ 2*C * (A-B) * A := by
    nlinarith only [h,mul_nonneg hC.le (sq_nonneg (A-B))]
  have hh' := le_of_mul_le_mul_right (show A*A ≤ 2*C * (A-B) * A by rwa [← sq]) (ha.lt_of_ne (Ne.symm hn))
  rw [sub_mul,one_mul,← div_eq_inv_mul]
  exact le_sub_comm.mpr ((div_le_iff₀' (by positivity : 0 < 2*C)).mpr hh')

theorem local_dilatation (hc : Continuous f) (ho : DirectAt f {x} x)
    (hd : HasFDerivAt f (fderiv ℝ f x) x) (hC : 1 ≤ C)
    (hs : ‖fderiv ℝ f x‖^2 ≤ C * |(fderiv ℝ f x).det|) :
    ‖second f x‖ ≤ (1-(2*C)⁻¹) * ‖first f x‖ := by
  have he : fderiv ℝ f x = wirtingerPartsCLM (first f x) (second f x) :=
    fderiv_eq_wirtingerPartsCLM f x
  rw [he] at hd
  have h := direct_order hc ho hd
  apply order_gap (norm_nonneg _) h hC
  refine (pow_le_pow_left₀ (norm_nonneg _) (operator_first f x) 2).trans (hs.trans ?_)
  rw [he,wirtinger_det,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))]

end LeanLibrary.Tuning
