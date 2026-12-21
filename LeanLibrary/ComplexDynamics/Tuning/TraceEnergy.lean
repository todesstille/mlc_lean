module

public import LeanLibrary.ComplexDynamics.Tuning.WeakLimit

/-! Uniform L² control of the conjugate derivative and passage of the Cauchy–Riemann trace to limits. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

variable {Ω : Opens ℂ} {M : ℕ → ℂ → ℂ} {L : ℕ → ℂ ≃ₜ ℂ}
  {W : ℕ → PlaneLp 2} {w₀ : PlaneLp 2} {B : ℝ} {a₀ : ℕ → ℝ}

theorem operator_second (f : ℂ → ℂ) (z : ℂ) : ‖second f z‖ ≤ ‖fderiv ℝ f z‖ := by
  let D := fderiv ℝ f z
  have ha := D.le_opNorm 1
  have hb := D.le_opNorm I
  simp only [norm_one,norm_I,mul_one] at ha hb
  rw [second,conjWirtingerDeriv_apply,norm_smul]
  simp only [smul_eq_mul,mul_one,norm_inv,norm_ofNat]
  have hc := norm_add_le (D 1) (I * D I)
  rw [norm_mul,norm_I,one_mul] at hc
  change (2:ℝ)⁻¹ * ‖D 1 + I * D I‖ ≤ ‖D‖
  linarith

theorem Bound.weak (h : Bound H C) (hb : IsBounded (Ω : Set ℂ)) :
    HasWeakFDerivOn volume Ω H (fderiv ℝ H) ∧
    MemLp (fderiv ℝ H) 2 (volume.restrict (Ω : Set ℂ)) := by
  obtain ⟨V,A,hv,_,_,hw,hm,_,hd⟩ := h _ hb
  have he : A =ᵐ[volume.restrict (V : Set ℂ)] fderiv ℝ H :=
    hd.mono fun _ hz => hz.1.fderiv.symm
  exact ⟨(hw.congr_ae_deriv he).mono (show Ω ≤ V from hv),
    (hm.ae_eq he).mono_measure (Measure.restrict_mono hv le_rfl)⟩

theorem Bound.energy (h : Bound H C) (hc : 0 ≤ C) (hb : IsBounded (Ω : Set ℂ))
    (hm : MapsTo H Ω (ball 0 R)) :
    (eLpNorm (fderiv ℝ H) 2 (volume.restrict (Ω : Set ℂ))).toReal ≤
      ((ENNReal.ofReal C * volume (ball (0:ℂ) R)) ^ (1 / (2:ℝ))).toReal := by
  have hd : DistortionOn H (fderiv ℝ H) Ω C := ae_restrict_of_ae (classical_bound h)
  let O : Opens ℂ := ⟨ball 0 R,isOpen_ball⟩
  have hh := pull_bound (U:=O) hc hd H.injective.injOn hm
    (fun _ => ContinuousLinearMap.id ℝ ℂ)
  simp only [pull,ContinuousLinearMap.id_comp,
    show ‖ContinuousLinearMap.id ℝ ℂ‖ₑ = 1 by rw [← ofReal_norm,ContinuousLinearMap.norm_id,ENNReal.ofReal_one],one_pow,
    setLIntegral_one] at hh
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (h.weak hb).2.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,ENNReal.rpow_two]
  exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top isBounded_ball.measure_lt_top.ne))
    (ENNReal.rpow_le_rpow hh (by norm_num))

theorem Bound.bar (h : Bound H C) (hb : IsBounded (Ω : Set ℂ)) :
    HasWeakConjWirtingerDerivOn volume Ω H (second H) ∧
    MemLp (second H) 2 (volume.restrict (Ω : Set ℂ)) := by
  obtain ⟨hw,hm⟩ := h.weak hb
  refine ⟨?_,hm.of_le (measurable_coeffs _).2.aestronglyMeasurable
    (.of_forall fun z => operator_second _ z)⟩
  unfold second
  simpa only [conjWirtingerDeriv_apply,smul_eq_mul,mul_one] using
    hw.hasWeakConjWirtingerDerivOn

theorem Bound.trace (h : Bound H C) (hb : IsBounded (Ω : Set ℂ)) (hi : K ⊆ Ω)
    (hz : ∀ᵐ z ∂volume.restrict K, second H z = 0) : TraceOn K H := by
  obtain ⟨hw,hm⟩ := h.weak hb
  refine ⟨Ω,_,hi,H.continuous.continuousOn,hw,hm,?_⟩
  filter_upwards [hz] with z hz
  simpa [second,conjWirtingerDeriv_apply] using hz

theorem Bound.lift_bar (h : Bound H C) (hb : IsBounded (Ω : Set ℂ)) :
    ∃ w : PlaneLp 2, HasWeakConjWirtingerDerivOn volume Ω H w ∧
      (w : ℂ → ℂ) =ᵐ[volume.restrict (Ω : Set ℂ)] second H ∧
      ‖w‖ ≤ (eLpNorm (fderiv ℝ H) 2 (volume.restrict (Ω : Set ℂ))).toReal := by
  have hm := Ω.isOpen.measurableSet
  obtain ⟨hw,he⟩ := h.bar hb
  let v := (Ω : Set ℂ).indicator (second H)
  have hv : MemLp v 2 volume := (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr he
  have hf : (hv.toLp v : ℂ → ℂ) =ᵐ[volume.restrict (Ω : Set ℂ)] second H := by
    filter_upwards [ae_restrict_of_ae hv.coeFn_toLp,ae_restrict_mem hm] with z hz hz'
    exact hz.trans (indicator_of_mem hz' _)
  refine ⟨hv.toLp v,hw.congr_ae_deriv hf.symm,hf,?_⟩
  rw [Lp.norm_toLp,eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
  exact ENNReal.toReal_mono (h.weak hb).2.eLpNorm_lt_top.ne
    (eLpNorm_mono he.aestronglyMeasurable (operator_second _))

theorem Bound.small_bar (h : Bound H C) (hb : IsBounded (Ω : Set ℂ)) (hi : K ⊆ Ω)
    (hs : ∀ᵐ z ∂volume.restrict K, ‖second H z‖ ≤ ‖a‖ * ‖first H z‖) :
    (eLpNorm (second H) 2 (volume.restrict K)).toReal ≤
      ‖a‖ * (eLpNorm (fderiv ℝ H) 2 (volume.restrict (Ω : Set ℂ))).toReal := by
  have hm := h.weak hb
  have hh : eLpNorm (second H) 2 (volume.restrict K) ≤
      eLpNorm (‖a‖ • (fderiv ℝ H)) 2 (volume.restrict (Ω : Set ℂ)) := by
    refine le_trans (eLpNorm_mono_ae (measurable_coeffs _).2.aestronglyMeasurable ?_)
      (eLpNorm_mono_measure _ (Measure.restrict_mono hi le_rfl))
    filter_upwards [hs] with z hz
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (norm_nonneg _)]
    exact hz.trans (mul_le_mul_of_nonneg_left (operator_first _ _) (norm_nonneg _))
  rw [eLpNorm_const_smul] at hh
  simpa only [ENNReal.toReal_mul,toReal_eNorm,Real.norm_of_nonneg (norm_nonneg _)] using ENNReal.toReal_mono
    (ENNReal.mul_ne_top eNorm_ne_top hm.2.eLpNorm_lt_top.ne) hh

theorem local_subsequence {s : ℕ → ℕ} (ht : TendstoLocallyUniformly M f atTop)
    (hs : Tendsto s atTop atTop) : TendstoLocallyUniformly (M ∘ s) f atTop := by
  refine tendstoLocallyUniformly_iff_forall_isCompact.mpr fun K hK =>
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  exact hs.eventually (Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp ht K hK) ε hε)

theorem local_bounded (ht : TendstoLocallyUniformly M f atTop)
    (hf : Continuous f) (hK : IsBounded K) :
    ∃ R : ℝ, ∀ᶠ i in atTop, MapsTo (M i) K (ball 0 R) := by
  have hc := hK.isCompact_closure
  obtain ⟨R,hr⟩ := (hc.image hf).isBounded.subset_ball 0
  refine ⟨1+R,?_⟩
  have hh := tendstoLocallyUniformly_iff_forall_isCompact.mp ht _ hc
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh 1 one_pos] with i hi z hz
  have he := hi z (subset_closure hz)
  rw [dist_comm] at he
  exact (dist_triangle _ (f z) _).trans_lt
    (add_lt_add he (mem_ball.mp (hr (mem_image_of_mem f (subset_closure hz)))))

/-- The compact set need not have empty interior, zero area, or regular
boundary. All that matters on it is a bound tending to zero for the
Beltrami coefficient of the approximating homeomorphisms. -/
theorem limit_trace {ε : ℕ → ℂ}
    (hK : IsCompact K) (hG : PlaneQC G) (hC : 0 ≤ C) (hL : ∀ i, Bound (L i) C)
    (ht : TendstoLocallyUniformly (fun i z => L i z) G atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (hs : ∀ i, ∀ᵐ z ∂volume.restrict K, ‖second (L i) z‖ ≤ ‖ε i‖ * ‖first (L i) z‖) :
    TraceOn K G := by
  obtain ⟨r,hr⟩ := hK.isBounded.subset_ball 0
  let Ω : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have hb : IsBounded (Ω : Set ℂ) := isBounded_ball
  obtain ⟨R,hR⟩ := local_bounded ht G.continuous hb
  let B := ((ENNReal.ofReal C * volume (ball (0:ℂ) R)) ^ (1 / (2:ℝ))).toReal
  choose W hw he hn using fun i => (hL i).lift_bar hb
  obtain ⟨s,w,hm,hw'⟩ := weak_extract (W:=W) (B:=B)
    (hR.mono fun i hi => (hn i).trans ((hL i).energy hC hb hi))
  have hl := weak_bar_limit (M:=fun i => ⇑(L (s i))) (fun i => (L (s i)).continuous)
    G.continuous (local_subsequence ht hm.tendsto_atTop)
    (.of_forall fun i => hw (s i)) hw'
  have hz : Tendsto (fun i => (eLpNorm (W i : ℂ → ℂ) 2 (volume.restrict K)).toReal)
      atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_
      (show Tendsto (fun i => ‖ε i‖ * B) atTop (𝓝 0) by simpa using hε.norm.mul_const B)
    filter_upwards [hR] with i hi
    have hu : (W i : ℂ → ℂ) =ᵐ[volume.restrict K] second (L i) :=
      ae_restrict_of_ae_restrict_of_subset hr (he i)
    rw [eLpNorm_congr_ae hu]
    exact ((hL i).small_bar hb hr (hs i)).trans
      (mul_le_mul_of_nonneg_left ((hL i).energy hC hb hi) (norm_nonneg _))
  have hzero := weak_vanish (W:=W ∘ s) hK hw' (hz.comp hm.tendsto_atTop)
  obtain ⟨D,_,hd⟩ := hG.bound
  have hg : Bound G D := fun _ h => (hd _ h).1
  refine hg.trace hb hr ?_
  filter_upwards [hzero,ae_restrict_of_ae_restrict_of_subset (show K ⊆ Ω from hr)
    (hl.ae_eq (hg.bar hb).1)] with z hz he
  exact he.symm.trans hz

end LeanLibrary.Tuning
