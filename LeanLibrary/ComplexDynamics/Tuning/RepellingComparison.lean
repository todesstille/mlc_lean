module

public import LeanLibrary.ComplexDynamics.Tuning.LogMean

/-! Sharp multiplier comparison without linearization or a choice of fundamental annulus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.RepellingDisk
variable {t w : ℂ}

/-- Multipliers of conjugate germs, in the logarithmic half-plane.
The lift is fixed by the germ of the conjugacy, independently of the
choice of distortion bound. Only the forward distortion is used. -/
theorem repelling_comparison_at (h : PlaneQC H)
    (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z)) (hb : b ≠ 0) :
    ∃ d : ℂ, Complex.exp d = b / deriv f x ∧ ∀ C : ℝ, 1 ≤ C →
      Surgery.Controlled C {x} H →
      ‖d‖ ≤ (C-1)/(C+1) * ‖2*(Real.log ‖deriv f x‖:ℂ)+d‖ := by
  obtain ⟨r,hr,l,hl⟩ := log_disk h x
  have hn := norm_pos_iff.mp (zero_lt_one.trans ha)
  have ho : ∀ᶠ z in 𝓝[≠] x, ContinuousAt f z :=
    (hf.eventually_analyticAt.filter_mono nhdsWithin_le_nhds).mono
      fun _ hz => hz.continuousAt
  obtain ⟨d,hd,hi⟩ := log_increment hr hl ho hf.differentiableAt.hasDerivAt hx hn hg he hb
  obtain ⟨Z,hZ,hz,he'⟩ := backward_orbit hf hx ha
  have hv := backward_scale hf.differentiableAt.hasDerivAt hx hn hZ hz he'
  have hm : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • l (Z n)) atTop (𝓝 (-d)) := by
    refine mean_decrement (u:=l ∘ Z) ?_
    simpa only [comp_def,he'] using hi.comp (hZ.comp (tendsto_add_atTop_nat 1))
  refine ⟨d,hd,fun C hC hc => ?_⟩
  let k := (C-1)/(C+1)
  have hk : k < 1 := (div_lt_one (by linarith : 0 < C+1)).mpr (by linarith)
  refine ge_of_tendsto ((show Tendsto id (𝓝[>] k) (𝓝 k) from tendsto_id.mono_right nhdsWithin_le_nhds).mul_const ‖2*(Real.log ‖deriv f x‖:ℂ)+d‖) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk)]
    with s hs hs'
  have hs₀ : 0 < s := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith) :
    0 ≤ (C-1)/(C+1)) hs
  have hs₁ : ‖(s:ℂ)‖ = s := by rw [norm_real,Real.norm_of_nonneg hs₀.le]
  obtain ⟨A,hA,c,hn',hp⟩ := sharp_factor_at h hC hc hs hs'
  obtain ⟨u,hu⟩ := hA.stretch_bound x (t:=(s:ℂ)) (by rwa [hs₁])
  obtain ⟨a,ht⟩ := log_offset hr hl (G:=A s) (hu.mono
    fun _ hz => ⟨hz.1,hz.2.1⟩) hn' hp
  have ht' : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim := hm.sub (ht'.smul (ht.comp hZ))
  simp only [comp_apply,smul_sub,sub_sub_cancel,zero_smul,sub_zero] at hlim
  exact mean_schwarz (hu.mono fun _ hz => hs₁ ▸ hz.2.2) hZ hlim hv

theorem repelling_log_bound_at (h : PlaneQC H) (hC : 1 ≤ C)
    (hc : Surgery.Controlled C {x} H)
    (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z)) (hb : b ≠ 0) :
    ∃ d : ℂ, Complex.exp d = b / deriv f x ∧ ‖d‖ ≤ (C-1) * Real.log ‖deriv f x‖ := by
  obtain ⟨d,hd,hu⟩ := repelling_comparison_at h hf hx ha hg he hb
  have hh := (hu C hC hc).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
    (div_nonneg (by linarith) (by linarith)))
  rw [norm_mul,Complex.norm_ofNat,norm_real,Real.norm_of_nonneg (Real.log_pos ha).le,
    div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < C+1)] at hh
  exact ⟨d,hd,by linarith⟩

theorem repelling_comparison (h : PlaneQC H)
    (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z)) (hb : b ≠ 0) :
    ∃ d : ℂ, Complex.exp d = b / deriv f x ∧ ∀ C : ℝ, 1 ≤ C →
      (∀ K : Set ℂ, IsBounded K → Surgery.Controlled C K H) →
      ‖d‖ ≤ (C-1)/(C+1) * ‖2*(Real.log ‖deriv f x‖:ℂ)+d‖ := by
  obtain ⟨d,hd,hu⟩ := repelling_comparison_at h hf hx ha hg he hb
  exact ⟨d,hd,fun C hC hc => hu C hC (hc {x} isBounded_singleton)⟩

theorem repelling_log_bound (h : PlaneQC H) (hC : 1 ≤ C)
    (hc : ∀ K : Set ℂ, IsBounded K → Surgery.Controlled C K H)
    (hf : AnalyticAt ℂ f x) (hx : f x = x) (ha : 1 < ‖deriv f x‖)
    (hg : HasDerivAt g b (H x)) (he : ∀ᶠ z in 𝓝 x, H (f z) = g (H z)) (hb : b ≠ 0) :
    ∃ d : ℂ, Complex.exp d = b / deriv f x ∧ ‖d‖ ≤ (C-1) * Real.log ‖deriv f x‖ :=
  repelling_log_bound_at h hC (hc {x} isBounded_singleton) hf hx ha hg he hb

end LeanLibrary.Tuning
