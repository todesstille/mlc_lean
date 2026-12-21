module

public import LeanLibrary.ComplexDynamics.ExteriorBranch.Ellipse

/-! A holomorphic lift in two principal square roots, with no change of sign. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExteriorBranch

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ComplexConjugate

open LeanLibrary.InouShishikura LeanLibrary.InouShishikuraDomain
open LeanLibrary.RepellingSheet LeanLibrary.RepellingDomain
open LeanLibrary.NearParabolicFamily LeanLibrary.ExteriorChart

variable {f g φ : ℂ → ℂ} {z w u v x y s t : ℂ} {r b : ℝ}

/-- The parameter of the preimage in the exterior ellipse coordinates. -/
def label (u : ℂ) := parameter (exterior u)

theorem label_spec (hu : u ∈ X) : label u ∈ disk ∧ J (label u) = exterior u :=
  parameter_spec (outside_inflated hu)

theorem label_analytic : AnalyticOnNhd ℂ label X := fun _ hu =>
  (parameter_analytic (outside_inflated hu)).comp (exterior_analytic _ (on_base hu))

theorem label_slit (hu : u ∈ X) : -label u ∈ slitPlane := by
  obtain ⟨ht,he⟩ := label_spec hu
  rw [mem_slitPlane_iff,neg_re,neg_im]
  by_cases hn : (label u).im = 0
  · left
    have hv : (label u).re ≠ 0 := fun hh => ht.1 (Complex.ext hh hn)
    have hi : (exterior u).im = 0 := by
      rw [← he,(components _).2,hn,neg_zero,zero_mul]
    have hr := exterior_not_positive (on_base hu) hi
    rw [← he] at hr
    by_contra! h
    have hp : 0 < (label u).re := lt_of_le_of_ne (by linarith) hv.symm
    have hm : 0 < ‖label u‖ := norm_pos_iff.mpr ht.1
    have hs : ‖label u‖ = (label u).re := by
      rw [← sq_eq_sq₀ hm.le hp.le,norm2,hn];ring
    have hk := (components (label u)).1
    rw [hs,mul_add,mul_div_assoc',sq,← div_div,
      mul_div_cancel_left₀ _ hp.ne'] at hk
    have hd := disk_small ht
    rw [hs] at hd
    linarith [(le_div_iff₀ hp).mpr (by linarith : 1*(label u).re ≤ 1.14)]
  · exact Or.inr (neg_ne_zero.mpr hn)

def ratio (φ : ℂ → ℂ) (u : ℂ) := normal φ (label u) / label u

theorem ratio_slit (hφ : IsNormalizer φ) (hu : u ∈ X) : ratio φ u ∈ slitPlane :=
  OddRotation.rotation_inv (normal_schlicht hφ) (label_spec hu).1.1 (label_spec hu).1.2.le

theorem ratio_analytic (hφ : IsNormalizer φ) : AnalyticOnNhd ℂ (ratio φ) X := by
  intro u hu
  have ha := (normal_schlicht hφ).differentiableOn.analyticOnNhd isOpen_ball
  exact ((ha _ (mem_ball_zero_iff.mpr (disk_small (label_spec hu).1))).comp
    (label_analytic _ hu)).div (label_analytic _ hu) (label_spec hu).1.1

def step (φ : ℂ → ℂ) (u : ℂ) :=
  ↑(Real.sqrt (4/1.14):ℝ) * Complex.sqrt (-label u) * Complex.sqrt (ratio φ u)

theorem step_analytic (hφ : IsNormalizer φ) : AnalyticOnNhd ℂ (step φ) X := by
  intro u hu
  have hs := differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane
  exact (analyticAt_const.mul ((hs _ (label_slit hu)).comp (f := fun z => -label z)
    (label_analytic _ hu).neg)).mul ((hs _ (ratio_slit hφ hu)).comp (ratio_analytic hφ _ hu))

theorem normal_eq (hu : u ∈ X) :
    normal φ (label u) = (-1.14/4) * φ (RepellingSheet.pre u) := by
  rw [normal,param_eq (label_spec hu).1.1,(label_spec hu).2,exterior_model (on_base hu)]

theorem step_sq (φ : ℂ → ℂ) (hu : u ∈ X) : step φ u ^ 2 = φ (RepellingSheet.pre u) := by
  have hn := (label_spec hu).1.1
  rw [step,mul_pow,mul_pow,← ofReal_pow,Real.sq_sqrt (by norm_num),Complex.sq_sqrt,
    Complex.sq_sqrt,ratio,normal_eq hu]
  push_cast
  field_simp

theorem positive_product (hx : 0 < x.re) (hy : 0 < y.re) : x*y ∈ slitPlane := by
  rw [mem_slitPlane_iff,mul_re,mul_im]
  by_cases hh : x.re*y.im + x.im*y.re = 0
  · have hl : x.im*y.im ≤ 0 := by
      apply nonpos_of_mul_nonpos_right _ hx
      linarith [mul_nonneg (sq_nonneg x.im) hy.le,
        congrArg (fun u : ℝ => u*x.im) hh]
    exact Or.inl (sub_pos.mpr (hl.trans_lt (mul_pos hx hy)))
  exact Or.inr hh

theorem step_slit (hφ : IsNormalizer φ) (hu : u ∈ X) : step φ u ∈ slitPlane := by
  have hp := (Complex.sqrt_re_pos_iff _).mpr (label_slit hu)
  have ht := (Complex.sqrt_re_pos_iff _).mpr (ratio_slit hφ hu)
  apply positive_product _ ht
  rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hp

theorem step_ne (hφ : IsNormalizer φ) (hu : u ∈ X) : step φ u ≠ 0 := by
  intro he
  have hh := step_slit hφ hu
  simp [he,mem_slitPlane_iff] at hh

theorem step_injective (hφ : IsNormalizer φ) : InjOn (step φ) X := by
  intro u hu v hv he
  have hh := congrArg (fun z : ℂ => z^2) he
  rw [step_sq _ hu,step_sq _ hv] at hh
  exact pre_injective (on_base hu) (on_base hv) (hφ.injOn (pre_mem hu) (pre_mem hv) hh)

theorem step_projects (h : Represents f φ) (hu : u ∈ X) :
    step φ u ^ 2 ∈ φ '' domainV ∧ f (step φ u ^ 2) = u^2 := by
  rw [step_sq _ hu];exact inverse_step h hu

end LeanLibrary.ExteriorBranch
