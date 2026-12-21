module

public import LeanLibrary.ComplexDynamics.Tuning.QuadraticLift
import TauCeti.Topology.Algebra.Module.Determinant

/-! Uniform control of the cut-off motion and its inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

namespace Variation

variable {μ : ℂ → ℂ → ℂ} {a b t z : ℂ} {R r C : ℝ} {U : Set ℂ}
  {p q : ℝ≥0∞} {k : ℝ≥0}

open LeanLibrary.ReturnFilledSet

variable {f b₀ e : ℂ → ℂ} {A : Set ℂ}

variable {G H : ℂ ≃ₜ ℂ} {g u v l : ℂ → ℂ}

open LeanLibrary.ExteriorLogarithm LeanLibrary.MarkedStraightening
variable {E K V : Set ℂ} {x y d : ℂ}

variable {B D J : Set ℂ} {F P : ℂ → ℂ} {L Q : ℂ ≃ₜ ℂ}

variable {n : ℕ} {c : ℂ}

variable {Z : ℂ → ℂ → ℂ} {φ : ℂ → ℂ}

theorem compact_uniform {P : ℂ × ℂ → Prop} (hk : IsCompact K)
    (hp : ∀ z ∈ K, ∀ᶠ p in 𝓝 (c,z), P p) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ K, P (t,z) := by
  have hi : {c} ×ˢ K ⊆ interior {p | P p} := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    obtain rfl : t = c := ht
    exact mem_interior_iff_mem_nhds.mpr (hp _ hz)
  obtain ⟨U,V,hu,_,ha,hb,h⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior hi
  filter_upwards [hu.mem_nhds (ha (mem_singleton _))] with t ht z hz
  exact interior_subset (h (show (t,z) ∈ U ×ˢ V from ⟨ht,hb hz⟩))

theorem close_homeo (hd : Differentiable ℝ f)
    (hb : ∀ z, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/2) :
    ∃ L : ℂ ≃ₜ ℂ, ⇑L = f := by
  let e := ContinuousLinearEquiv.refl ℝ ℂ
  have hp : ApproximatesLinearOn f (e : ℂ →L[ℝ] ℂ) univ (1/2) := by
    have hc : Differentiable ℝ (f - id) := hd.sub differentiable_id
    have he (z) (_ : z ∈ (univ : Set ℂ)) : ‖fderiv ℝ (f - id) z‖ ≤ 1/2 := by
      rw [fderiv_sub (hd z) differentiableAt_id,fderiv_id]
      exact hb z
    intro x hx y hy
    have hh := (convex_univ).norm_image_sub_le_of_norm_fderiv_le (fun z _ => hc z) he hy hx
    simp only [Pi.sub_apply,id_eq] at hh
    change ‖f x - f y - (x-y)‖ ≤ _
    rw [show f x - f y - (x-y) = f x - x - (f y - y) by ring]
    simpa using hh
  have lt : (1/2:ℝ≥0) < ‖(e.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change _ < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹
    rw [ContinuousLinearMap.nnNorm_id,inv_one]
    norm_num
  exact ⟨hp.toHomeomorph f (Or.inr lt),rfl⟩

theorem inverse_smooth (h : ContDiff ℝ 1 L) (hp : ∀ z, 0 < (fderiv ℝ L z).det) :
    ContDiff ℝ 1 L.symm ∧ ∀ z, 0 < (fderiv ℝ L.symm z).det := by
  have hi : ContDiff ℝ 1 L.symm := by
    rw [contDiff_iff_contDiffAt]
    intro z
    obtain ⟨D,hD⟩ := parts_invertible (parts_lt (hp (L.symm z)))
    have hd := (h.differentiable one_ne_zero (L.symm z)).hasFDerivAt
    unfold first second at hD
    rw [fderiv_eq_wirtingerPartsCLM,← hD] at hd
    exact L.toOpenPartialHomeomorph.contDiffAt_symm (f₀':=D) (mem_univ _) hd h.contDiffAt
  refine ⟨hi,fun z => ?_⟩
  have he := (h.differentiable one_ne_zero (L.symm z)).hasFDerivAt.comp z
    (hi.differentiable one_ne_zero z).hasFDerivAt
  rw [show (⇑L ∘ ⇑L.symm) = id from funext L.apply_symm_apply] at he
  have hdet := congrArg ContinuousLinearMap.det (he.unique (hasFDerivAt_id _))
  rw [ContinuousLinearMap.det_comp] at hdet
  have hh : 0 < (ContinuousLinearMap.id ℝ ℂ).det := by
    change 0 < LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    simp
  rw [← hdet] at hh
  exact pos_of_mul_pos_right hh (hp _).le

structure Small (f : ℂ → ℂ) (z : ℂ) : Prop where
  smooth : ContDiffAt ℝ 1 f z
  close : ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ < 1/2
  ratio : ‖second f z‖ < (1/2) * ‖first f z‖

theorem Small.det (h : Small f z) : 0 < (fderiv ℝ f z).det := by
  have hh := h.ratio.trans_le (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
  rw [fderiv_eq_wirtingerPartsCLM,wirtinger_det]
  exact sub_pos.mpr (pow_lt_pow_left₀ hh (norm_nonneg _) (by decide : 2 ≠ 0))

theorem Small.nonzero (h : Small f z) : first f z ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt (parts_lt h.det))

theorem small_at_base (h : ContDiffAt ℝ 1 (uncurry Z) (c,z)) (hi : Z c = id) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z), Small (Z p.1) p.2 := by
  have hh : ContDiffAt ℝ 1 (uncurry (fun w : ℂ × ℂ => Z w.1)) ((c,z),z) :=
    h.comp (f:=fun p : (ℂ × ℂ) × ℂ => (p.1.1,p.2)) ((c,z),z)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have he : ContinuousAt (fun w : ℂ × ℂ => fderiv ℝ (Z w.1) w.2) (c,z) :=
    (ContDiffAt.fderiv (m:=0) (f:=fun w : ℂ × ℂ => Z w.1) hh contDiffAt_snd (by simp)).continuousAt
  have hf : ContinuousAt (fun w : ℂ × ℂ => first (Z w.1) w.2) (c,z) := by
    simp only [first,wirtingerDeriv_apply]
    exact ((he.clm_apply continuousAt_const).sub
      ((he.clm_apply continuousAt_const).const_smul I)).const_smul (2:ℂ)⁻¹
  have hs : ContinuousAt (fun w : ℂ × ℂ => second (Z w.1) w.2) (c,z) := by
    simp only [second,conjWirtingerDeriv_apply]
    exact ((he.clm_apply continuousAt_const).add
      ((he.clm_apply continuousAt_const).const_smul I)).const_smul (2:ℂ)⁻¹
  have hu : ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z),
      ‖fderiv ℝ (Z p.1) p.2 - ContinuousLinearMap.id ℝ ℂ‖ < 1/2 :=
    (he.sub continuousAt_const).norm.eventually (gt_mem_nhds (by simp [hi,fderiv_id]))
  have hv : ∀ᶠ p : ℂ × ℂ in 𝓝 (c,z), ‖second (Z p.1) p.2‖ < (1/2) * ‖first (Z p.1) p.2‖ :=
    hs.norm.eventually_lt (hf.norm.const_mul (1/2)) (by
      simp only [hi,second_zero differentiableAt_id,norm_zero,first,
        differentiableAt_id.wirtingerDeriv_eq_fderiv,fderiv_id,ContinuousLinearMap.id_apply]
      norm_num)
  filter_upwards [hu,hv,h.eventually (by simp)] with p hp hv' h'
  exact ⟨h'.comp (f:=fun w => (p.1,w)) p.2 (contDiffAt_const.prodMk contDiffAt_id),hp,hv'⟩

theorem uniform_lift (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hr : ∀ z ∈ tsupport φ, deriv ((quadraticMap c)^[n]) z ≠ 0) :
    ∀ᶠ t in 𝓝 c, let Z := blend φ (liftAt c n)
      (∀ z, Small (Z t) z) ∧ (∀ z ∈ tsupport φ, AnalyticAt ℂ (liftAt c n) (t,z) ∧
        (quadraticMap t)^[n] (liftAt c n (t,z)) = (quadraticMap c)^[n] z) := by
  let Z := blend φ (liftAt c n)
  have he : ∀ᶠ t in 𝓝 c, ∀ z ∈ tsupport φ,
      Small (Z t) z ∧ AnalyticAt ℂ (liftAt c n) (t,z) ∧
        (quadraticMap t)^[n] (liftAt c n (t,z)) = (quadraticMap c)^[n] z := by
    apply compact_uniform (P:=fun p => Small (Z p.1) p.2 ∧ AnalyticAt ℂ (liftAt c n) p ∧
        (quadraticMap p.1)^[n] (liftAt c n p) = (quadraticMap c)^[n] p.2) hc
    intro z hz
    obtain ⟨ha,hb⟩ := lift_regular (hr z hz)
    exact (small_at_base (blend_smooth hφ (fun _ => ha)) (blend_base _ _ _)).and
      (ha.eventually_analyticAt.and hb)
  filter_upwards [he] with t ht
  refine ⟨fun z => ?_,fun z hz => (ht z hz).2⟩
  by_cases hz : z ∈ tsupport φ
  · exact (ht z hz).1
  have hh : Z t =ᶠ[𝓝 z] id := blend_outside hz t
  change Small (Z t) z
  refine ⟨contDiffAt_id.congr_of_eventuallyEq hh,by simp [hh.fderiv_eq (𝕜:=ℝ),fderiv_id],?_⟩
  have hd := differentiableAt_id.congr_of_eventuallyEq hh (𝕜:=ℂ)
  rw [second_zero hd,norm_zero,first,hd.wirtingerDeriv_eq_fderiv,hh.fderiv_eq,fderiv_id]
  norm_num

theorem small_homeo (h : ∀ z, Small f z) :
    ∃ L : ℂ ≃ₜ ℂ, ⇑L = f ∧ ContDiff ℝ 1 L ∧ ContDiff ℝ 1 L.symm ∧
      ∀ z, 0 < (fderiv ℝ L.symm z).det := by
  have hd : ContDiff ℝ 1 f := contDiff_iff_contDiffAt.mpr fun z => (h z).smooth
  obtain ⟨L,hl⟩ := close_homeo (hd.differentiable one_ne_zero) (fun z => (h z).close.le)
  subst f
  exact ⟨L,rfl,hd,inverse_smooth hd fun z => (h z).det⟩

theorem lift_coefficients (hφ : ContDiff ℝ 1 φ) (hu : IsOpen U) (hs : tsupport φ ⊆ closedBall 0 R)
    (h : ∀ t ∈ U, (∀ z, Small (blend φ (liftAt c n) t) z) ∧
      (∀ z ∈ tsupport φ, AnalyticAt ℂ (liftAt c n) (t,z))) :
    let Z := blend φ (liftAt c n)
    let μ := fun t => second (Z t) / first (Z t)
    Coefficients U μ (1/2) R ∧ ∀ t ∈ U, Measurable (μ t) := by
  let Z := blend φ (liftAt c n)
  let μ := fun t => second (Z t) / first (Z t)
  have hm (t : ℂ) (ht : t ∈ U) : Measurable (μ t) := by
    have hc : ContDiff ℝ 1 (Z t) := contDiff_iff_contDiffAt.mpr fun z => ((h t ht).1 z).smooth
    exact (hc.continuous_conjWirtingerDeriv_apply 1).measurable.div (first_continuous hc).measurable
  have hb (t : ℂ) (ht : t ∈ U) (z : ℂ) : ‖μ t z‖ ≤ ((1/2:ℝ≥0):ℝ) := by
    have he := (h t ht).1 z
    rw [show μ t z = _ from Pi.div_apply (second (Z t)) (first (Z t)) z,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr he.nonzero)).mpr (by simpa using he.ratio.le)
  refine ⟨⟨hu,by norm_num,?_,hb,fun t ht =>
    ⟨(hm t ht).aestronglyMeasurable,.of_forall (hb t ht),.of_forall fun z hz => ?_⟩⟩,hm⟩
  · intro z t ht
    obtain ⟨ha,hb'⟩ := blend_parts hφ ((h t ht).2 z)
    exact (hb'.div ha ((h t ht).1 z).nonzero).differentiableWithinAt
  have he : Z t =ᶠ[𝓝 z] id := blend_outside (fun h => hz (hs h)) t
  exact show μ t z = 0 by
    rw [show μ t z = _ from Pi.div_apply (second (Z t)) (first (Z t)) z,
      second_zero (differentiableAt_id.congr_of_eventuallyEq he),zero_div]

end Variation

end LeanLibrary.Tuning
