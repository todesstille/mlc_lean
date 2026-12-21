module

public import LeanLibrary.ComplexDynamics.Tuning.MotionSchwarz

/-! Sharp local dilatation and factorization at an arbitrary point. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.DiskRadical LeanLibrary.ExteriorLogarithm LeanLibrary.RepellingDisk
variable {t w : ℂ}

/-- Choose a direction in which both Wirtinger summands are aligned. -/
theorem wirtinger_max (a b : ℂ) : ‖a‖ + ‖b‖ ≤ ‖wirtingerPartsCLM a b‖ := by
  by_cases hn : a = 0 ∨ b = 0
  · have h := (wirtingerPartsCLM a b).le_opNorm 1
    rcases hn with rfl | rfl <;> simpa [wirtingerPartsCLM_apply] using h
  obtain ⟨ha,hb⟩ := not_or.mp hn
  have ha' := norm_pos_iff.mpr ha
  have hb' := norm_pos_iff.mpr hb
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq
    (b * (‖a‖ : ℂ) / (a * (‖b‖ : ℂ))) (by decide : 0 < 2)
  have hw' : ‖w‖ = 1 := by
    have hh := congrArg norm hw
    rw [norm_pow,norm_div,norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg ha'.le,
      Real.norm_of_nonneg hb'.le,mul_comm ‖b‖,div_self (by positivity)] at hh
    nlinarith [norm_nonneg w]
  have he : wirtingerPartsCLM a b w * w = ((‖a‖ : ℂ) + ‖b‖) * (b / ‖b‖) := by
    rw [wirtingerPartsCLM_apply,smul_eq_mul,smul_eq_mul,add_mul,mul_right_comm (conj w),
      Complex.conj_mul',hw',ofReal_one,show w*a*w = w^2*a by ring,hw]
    have hb'' : (‖b‖:ℂ) ≠ 0 := ofReal_ne_zero.mpr hb'.ne'
    field_simp
  have hh := congrArg norm he
  rw [norm_mul,hw',mul_one,norm_mul,← ofReal_add,norm_real,
    Real.norm_of_nonneg (by positivity),norm_div,norm_real,Real.norm_of_nonneg hb'.le,
    div_self hb'.ne',mul_one] at hh
  simpa only [hh,hw',mul_one] using (wirtingerPartsCLM a b).le_opNorm w

theorem sharp_dilatation (hc : Continuous f) (ho : DirectAt f {x} x)
    (hd : HasFDerivAt f (fderiv ℝ f x) x) (hC : 1 ≤ C)
    (hs : ‖fderiv ℝ f x‖^2 ≤ C * |(fderiv ℝ f x).det|) :
    ‖second f x‖ ≤ (C-1)/(C+1) * ‖first f x‖ := by
  have he : fderiv ℝ f x = wirtingerPartsCLM (first f x) (second f x) :=
    fderiv_eq_wirtingerPartsCLM f x
  rw [he] at hd hs
  have h := direct_order hc ho hd
  rw [wirtinger_det,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))] at hs
  have ht := (pow_le_pow_left₀ (by positivity) (wirtinger_max (first f x) (second f x)) 2).trans hs
  by_cases ha : first f x = 0
  · simpa [ha] using h
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < C+1)]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr ha)
    (norm_nonneg (second f x)))
  linarith

/-- For every larger disk parameter the given chart factors locally
through the corresponding member of a normalized holomorphic motion. -/
theorem sharp_factor_at (h : PlaneQC H) (hC : 1 ≤ C)
    (hb : Surgery.Controlled C {x} H)
    (hs : (C-1)/(C+1) < s) (hs' : s < 1) :
    ∃ A : ℂ → ℂ ≃ₜ ℂ, MovingPlane A ∧
      ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (H ∘ (A s).symm) c (A s x) := by
  let R := ‖x‖+1
  let k : ℝ≥0 := ⟨(C-1)/(C+1),div_nonneg (by linarith) (by linarith)⟩
  have hp : (k : ℝ) < s := hs
  have hn := k.coe_nonneg.trans_lt hp
  have hk : k < 1 := hp.trans hs'
  obtain ⟨V,F,hx,hc,hi,hw,hm,hC',hd'⟩ := hb
  let T : Opens ℂ := ⟨(V : Set ℂ) ∩ ball 0 R,V.isOpen.inter isOpen_ball⟩
  have hx' : x ∈ T := ⟨hx rfl,mem_ball_zero_iff.mpr (by unfold R; linarith)⟩
  have hb' : Surgery.Controlled C (T : Set ℂ) H :=
    ⟨V,F,inter_subset_left,hc,hi,hw,hm,hC',hd'⟩
  obtain ⟨hd,hE⟩ := clipped_region (k:=k) (R:=R) (T:=T) inter_subset_right hb'
    (fun z hz => sharp_dilatation H.continuous (h.direct {z} z rfl) hz hC)
  let μ := (T : Set ℂ).indicator (second H / first H)
  let ν := (s:ℂ)⁻¹ • μ
  let j : ℝ≥0 := ⟨(k:ℝ)/s,div_nonneg k.coe_nonneg hn.le⟩
  have hj : j < 1 := show (k:ℝ)/s < 1 from (div_lt_one hn).mpr hp
  have hv : Data ν j R := by
    refine ⟨hd.measurable.const_smul _,?_,?_⟩
    · filter_upwards [hd.bound] with z hz
      rw [show ν z = (s:ℂ)⁻¹ * μ z from rfl,norm_mul,norm_inv,norm_real,
        Real.norm_of_nonneg hn.le,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hz hn.le
    · filter_upwards [hd.outside] with z hz
      intro h'
      exact show (s:ℂ)⁻¹ * (T : Set ℂ).indicator (second H / first H) z = 0 by rw [hz h',mul_zero]
  obtain ⟨A,hA,hv'⟩ := solution_motion hv hj
  obtain ⟨p,u,v,hp',hG⟩ := hv' s (by simpa [Real.norm_of_nonneg hn.le] using hs'.le)
  rw [show (s:ℂ) • ν = μ from smul_inv_smul₀ (ofReal_ne_zero.mpr hn.ne') μ] at hG
  let G := A s
  have hm := measurable_parts (measurable_coeffs H).1
    ((((measurable_coeffs H).2.div (measurable_coeffs H).1).indicator T.isOpen.measurableSet).mul
      (measurable_coeffs H).1)
  have he : DifferentiableOn ℂ (H ∘ G.symm) (G '' (T : Set ℂ)) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (factor hG hp' hk hd H.continuous hm (hE _ (by rwa [G.symm_apply_apply]))
      (.of_forall fun w => ⟨first H w,rfl⟩)).differentiableWithinAt
  have ha := he.analyticOnNhd (G.isOpenMap _ T.isOpen) (G x) (mem_image_of_mem _ hx')
  exact ⟨A,hA,_,(exists_injOn_nhds_iff_deriv_ne_zero ha).mp
    ⟨univ,univ_mem,(H.injective.comp G.symm.injective).injOn⟩,ha.differentiableAt.hasDerivAt⟩

theorem sharp_factor (h : PlaneQC H) (hC : 1 ≤ C)
    (hb : ∀ K : Set ℂ, IsBounded K → Surgery.Controlled C K H)
    (x : ℂ) (hs : (C-1)/(C+1) < s) (hs' : s < 1) :
    ∃ A : ℂ → ℂ ≃ₜ ℂ, MovingPlane A ∧
      ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (H ∘ (A s).symm) c (A s x) :=
  sharp_factor_at h hC (hb {x} isBounded_singleton) hs hs'

end LeanLibrary.Tuning
