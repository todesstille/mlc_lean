module

public import LeanLibrary.ComplexDynamics.Tuning.Resolvent

/-! Holomorphic parameter dependence for a uniformly bounded family of
Beltrami coefficients with common compact support. -/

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

/-- Two applications of Schwarz give a common Cauchy modulus for slopes.
There is no need to choose measurable representatives of the derivatives. -/
theorem slope_control {f : ℂ → ℂ} (hr : 0 < r) (ha : a ∈ ball t r) (hb : b ∈ ball t r)
    (han : a ≠ t) (hbn : b ≠ t) (hf : DifferentiableOn ℂ f (ball t r))
    (hk : ∀ s ∈ ball t r, ‖f s‖ ≤ C) :
    ‖_root_.slope f t a - _root_.slope f t b‖ ≤
      (2*(2*C/r)/r) * (dist a t + dist b t) := by
  have bound {g : ℂ → ℂ} {B : ℝ} (h : ∀ z ∈ ball t r, ‖g z‖ ≤ B) :
      MapsTo g (ball t r) (closedBall (g t) (2*B)) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by rw [two_mul]; exact add_le_add (h _ hz) (h _ (mem_ball_self hr)))
  have hh := bound (g := dslope f t) (B := 2*C/r) fun _ hz =>
    Complex.norm_dslope_le_div_of_mapsTo_ball hf (bound hk) hz
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds t hr)).mpr hf
  rw [← dslope_of_ne f han,← dslope_of_ne f hbn,← dist_eq_norm,mul_add]
  exact (dist_triangle_right _ _ _).trans (add_le_add
    (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hh ha)
    (Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hh hb))

section
variable [Fact (1 ≤ p)]
local notation "Op" => PlaneLp p →L[ℂ] PlaneLp p

theorem slope_mul {A : ℂ → Op} {T : Op}
    (h : ∀ s ∈ U, ∀ h, ∀ᵐ z ∂volume, A s h z = μ s z * T h z)
    (ht : t ∈ U) (ha : a ∈ U) (x : PlaneLp p) :
    ∀ᵐ z ∂volume, _root_.slope A t a x z =
      _root_.slope (fun s => μ s z) t a * T x z := by
  rw [slope_def_module,smul_apply,sub_apply]
  filter_upwards [Lp.coeFn_smul ((a-t)⁻¹) (A a x - A t x),Lp.coeFn_sub (A a x) (A t x),
    h a ha x,h t ht x] with z h1 h2 h3 h4
  rw [h1,Pi.smul_apply,smul_eq_mul,h2,Pi.sub_apply,h3,h4,slope_def_module,smul_eq_mul]
  ring

theorem differentiable_operator {A : ℂ → Op} {T : Op} (ho : IsOpen U)
    (hm : ∀ z, DifferentiableOn ℂ (fun s => μ s z) U)
    (hk : ∀ s ∈ U, ∀ z, ‖μ s z‖ ≤ C)
    (h : ∀ s ∈ U, ∀ h, ∀ᵐ z ∂volume, A s h z = μ s z * T h z)
    (ht : t ∈ U) : DifferentiableAt ℂ A t := by
  obtain ⟨r,hr,hi⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  let B := 2*(2*C/r)/r
  have hC : 0 ≤ C := (norm_nonneg _).trans (hk t ht 0)
  have hB : 0 ≤ B := by unfold B; positivity
  have hc : Cauchy (Filter.map (_root_.slope A t) (𝓝[≠] t)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    have hh : Tendsto (fun u : ℂ => B * dist u t * ‖T‖) (𝓝 t) (𝓝 0) := by
      simpa using (show Continuous (fun u : ℂ => B * dist u t * ‖T‖) by fun_prop).tendsto t
    let V := {u | u ∈ ball t r ∧ u ≠ t ∧ B * dist u t * ‖T‖ < ε/2}
    have hv : V ∈ 𝓝[≠] t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hr))
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (hh.eventually (gt_mem_nhds (half_pos hε)))))
    refine ⟨_root_.slope A t '' V,image_mem_map hv,?_⟩
    rintro _ ⟨a,⟨ha,hna,ha'⟩,rfl⟩ _ ⟨b,⟨hb,hnb,hb'⟩,rfl⟩
    rw [dist_eq_norm]
    let D := B * (dist a t + dist b t)
    have hD : 0 ≤ D := by unfold D; positivity
    refine lt_of_le_of_lt (b := D * ‖T‖) ?_ (by unfold D; rw [mul_add,add_mul]; linarith)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [sub_apply,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.le_opNorm x) hD)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [slope_mul h ht (hi ha) x,slope_mul h ht (hi hb) x,
      Lp.coeFn_sub (_root_.slope A t a x) (_root_.slope A t b x)] with z h1 h2 h3
    rw [h3,Pi.sub_apply,h1,h2,← sub_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (slope_control hr ha hb hna hnb ((hm z).mono hi) (fun u hu => hk u (hi hu) z)) (norm_nonneg _)
  obtain ⟨L,hL⟩ := cauchy_iff_exists_le_nhds.mp hc
  exact (hasDerivAt_iff_tendsto_slope.mpr
    (show Tendsto (_root_.slope A t) (𝓝[≠] t) (𝓝 L) from hL)).differentiableAt

end

structure Coefficients (U : Set ℂ) (μ : ℂ → ℂ → ℂ) (k : ℝ≥0) (R : ℝ) : Prop where
  domain : IsOpen U
  small : k < 1
  holomorphic : ∀ z, DifferentiableOn ℂ (fun t => μ t z) U
  bound : ∀ t ∈ U, ∀ z, ‖μ t z‖ ≤ (k:ℝ)
  data : ∀ t ∈ U, Data (μ t) k R

theorem Coefficients.operator [Fact (1 ≤ p)] (h : Coefficients U μ k R)
    (T : PlaneLp p →L[ℂ] PlaneLp p) :
    ∃ A : ℂ → PlaneLp p →L[ℂ] PlaneLp p, ∀ t ∈ U,
      DifferentiableAt ℂ A t ∧ ‖A t‖ ≤ (k:ℝ) * ‖T‖ ∧
        ∀ x, ∀ᵐ z ∂volume, A t x z = μ t z * T x z := by
  choose! A ha he using fun t ht => multiplier_operator (h.data t ht) T
  exact ⟨A, fun t ht => ⟨differentiable_operator h.domain h.holomorphic h.bound he ht,
    ha t ht,he t ht⟩⟩

theorem Coefficients.source [Fact (1 ≤ p)] (h : Coefficients U μ k R)
    (T : PlaneLp p →L[ℂ] PlaneLp p) (hT : (k : ℝ) * ‖T‖ < 1) :
    ∃ B : ℂ → PlaneLp p, ∀ t ∈ U,
      DifferentiableAt ℂ B t ∧ Source T (μ t) (μ t) (B t) ∧
        ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → B t z = 0 := by
  obtain ⟨A,ha⟩ := h.operator T
  obtain ⟨M,hm⟩ := h.operator (ContinuousLinearMap.id ℂ (PlaneLp p))
  let v : PlaneLp p := indicatorConstLp p (measurableSet_closedBall (x := (0:ℂ)) (ε := R))
    measure_closedBall_lt_top.ne (1:ℂ)
  have hv : (v : ℂ → ℂ) =ᵐ[volume] (closedBall (0:ℂ) R).indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  let L := fun t => 1 - A t
  let B := fun t => Ring.inverse (L t) (M t v)
  refine ⟨B,fun t ht => ?_⟩
  have hh : IsUnit (L t) := isUnit_one_sub_of_norm_lt_one ((ha t ht).2.1.trans_lt hT)
  have hs : L t (B t) = M t v := by
    rw [show L t (B t) = (L t * Ring.inverse (L t)) (M t v) from rfl,
      Ring.mul_inverse_cancel _ hh]
    rfl
  change B t - A t (B t) = M t v at hs
  have he := sub_eq_iff_eq_add.mp hs
  have hm' : ∀ᵐ z ∂volume, M t v z = μ t z := by
    filter_upwards [(hm t ht).2.2 v,hv,(h.data t ht).outside] with z hz hv' ho
    change M t v z = μ t z * v z at hz
    by_cases hn : z ∈ closedBall (0:ℂ) R
    · rw [hz,hv',indicator_of_mem hn,mul_one]
    rw [hz,ho hn,zero_mul]
  have hsource : Source T (μ t) (μ t) (B t) := by
    filter_upwards [Lp.coeFn_add (M t v) (A t (B t)),hm',(ha t ht).2.2 (B t)] with z hz hm' ha'
    calc
      B t z = (M t v + A t (B t)) z := by rw [← he]
      _ = _ := by rw [hz,Pi.add_apply,hm',ha']
  refine ⟨?_,hsource,?_⟩
  · have hl : DifferentiableAt ℂ L t := (differentiableAt_const _).sub (ha t ht).1
    exact ((differentiableAt_inverse hh).comp _ hl).clm_apply
      ((hm t ht).1.clm_apply (differentiableAt_const v))
  · filter_upwards [hsource,(h.data t ht).outside] with z hz h' using fun hh => by
      rw [hz]; simp [h' hh]

/-- Every point of the normalized solution moves holomorphically when
the coefficient is holomorphic pointwise on a common parameter domain. -/
theorem Coefficients.motion {A : ℂ → ℂ → ℂ} (h : Coefficients U μ k R)
    (hs : ∀ t ∈ U, ∃ p u v, 2 ≤ p ∧ Solution (μ t) p (A t) u v) (x : ℂ) :
    DifferentiableOn ℂ (fun t => A t x) U := by
  have hk := h.small
  obtain ⟨p,q,C,hp,ht,hq,hc,hn,hB⟩ := beurling_exponent hk
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'.le⟩
  let T := beurlingLp (F:=ℂ) p hp' ht
  have hT : (k:ℝ) * ‖T‖ < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hB inferInstance) k.2) (by exact_mod_cast hn)
  obtain ⟨B,hb⟩ := h.source T hT
  obtain ⟨L,hL⟩ := point_functional (p:=p) hq R x
  have he : EqOn (fun t => A t x) (fun t => x + L (B t)) U := by
    intro t ht'
    obtain ⟨_,u,v,hl,h'⟩ := hs t ht'
    obtain ⟨_,he,ho⟩ := hb t ht'
    have h'' := (principal_of_source hp' ht hq (h.data t ht') _ he).1
    change A t x = x + L (B t)
    rw [(solution_unique hk (h.data t ht') hl hp.le h' h'').1,hL _ ho]
    rfl
  apply DifferentiableOn.congr _ he
  exact fun t ht' => (differentiableAt_const x |>.add
    (L.differentiableAt.comp t (hb t ht').1)).differentiableWithinAt

end Variation

end LeanLibrary.Tuning
