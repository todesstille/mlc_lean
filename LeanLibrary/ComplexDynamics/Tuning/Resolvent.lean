module

public import LeanLibrary.ComplexDynamics.Tuning.Neutral

/-! Holomorphic dependence of principal solutions on complex multiples of a coefficient. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

section
variable [Fact (1 ≤ p)] {C₀ : ℝ≥0}

theorem point_functional (hq : q < 2) [p.HolderConjugate q] (R : ℝ) (x : ℂ) :
    ∃ B : PlaneLp p →L[ℂ] ℂ, ∀ h : PlaneLp p,
      (∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → h z = 0) →
      B h = cauchyTransform (h : ℂ → ℂ) x := by
  let L : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  have : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let F := fun z => truncatedCauchyKernel (R+‖x‖) (x-z)
  have hm : MeasurePreserving (fun z => x-z) volume volume := by
    simpa only [comp_def,sub_eq_add_neg] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  have hf : MemLp F q volume := (memLp_truncatedCauchyKernel hq _).comp_measurePreserving hm
  refine ⟨(Real.pi:ℂ)⁻¹ • L.lpPairing volume q p (hf.toLp F),?_⟩
  intro h hh
  have hi := cutoff_ae hh
  rw [smul_apply,ContinuousLinearMap.lpPairing_eq_integral,← cauchyTransform_congr_ae hi,
    cauchyTransform_eq_truncatedCauchyKernel_convolution support_indicator_subset
      (mem_closedBall_zero_iff.mpr (le_refl ‖x‖)),convolution_eq_swap]
  congr 1
  apply integral_congr_ae
  filter_upwards [hi,hf.coeFn_toLp] with z hz he
  rw [he,hz]
  rfl

theorem multiplier_operator (d : Data μ k R) (T : PlaneLp p →L[ℂ] PlaneLp p) :
    ∃ A : PlaneLp p →L[ℂ] PlaneLp p, ‖A‖ ≤ (k:ℝ) * ‖T‖ ∧
      ∀ h, ∀ᵐ z ∂volume, A h z = μ z * T h z := by
  have hm := memLp_top_of_bound d.measurable k d.bound
  have ht (h : PlaneLp p) : MemLp (μ * (T h : ℂ → ℂ)) p volume := hm.mul (Lp.memLp (T h))
  let A : PlaneLp p →ₗ[ℂ] PlaneLp p := {
    toFun := fun h => (ht h).toLp _
    map_add' := by
      intro a b
      apply Lp.ext
      filter_upwards [(ht (a+b)).coeFn_toLp,Lp.coeFn_add ((ht a).toLp _) ((ht b).toLp _),
        (ht a).coeFn_toLp,(ht b).coeFn_toLp,Lp.coeFn_add (T a) (T b)] with z hz he ha hb ht'
      rw [hz,he,Pi.add_apply,ha,hb,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,map_add,ht',Pi.add_apply,mul_add]
    map_smul' := by
      intro a h
      apply Lp.ext
      filter_upwards [(ht (a • h)).coeFn_toLp,Lp.coeFn_smul a ((ht h).toLp _),
        (ht h).coeFn_toLp,Lp.coeFn_smul a (T h)] with z hz he hh ht'
      rw [hz]
      simp only [RingHom.id_apply,he,Pi.smul_apply,hh,Pi.mul_apply,map_smul,ht',smul_eq_mul]
      ring }
  have hb (h : PlaneLp p) : ‖A h‖ ≤ (k:ℝ) * ‖T‖ * ‖h‖ := by
    rw [mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (T.le_opNorm h) k.2)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [d.bound,(ht h).coeFn_toLp] with z hz he
    change ‖(ht h).toLp _ z‖ ≤ _
    rw [he,Pi.mul_apply,norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  exact ⟨A.mkContinuous _ hb,A.mkContinuous_norm_le (by positivity) hb,fun h => (ht h).coeFn_toLp⟩

end

theorem disk_data (d : Data μ k R) (ha : ‖a‖ ≤ 1) : Data (a • μ) k R := by
  refine ⟨d.measurable.const_smul a,?_,?_⟩
  · filter_upwards [d.bound] with z hz
    rw [Pi.smul_apply,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hz
  · filter_upwards [d.outside] with z hz using fun h => by simp [hz h]

theorem analytic_source [Fact (1 ≤ p)] (d : Data μ k R)
    (T : PlaneLp p →L[ℂ] PlaneLp p) (hT : (k : ℝ) * ‖T‖ < 1) :
    ∃ B : ℂ → PlaneLp p, ∀ t : ℂ, ‖t‖ ≤ 1 →
      DifferentiableAt ℂ B t ∧ Source T (t • μ) (t • μ) (B t) ∧
        ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → B t z = 0 := by
  obtain ⟨A,hA,hv⟩ := multiplier_operator d T
  let L := fun t : ℂ => 1 - t • A
  let m := (d.mem p).toLp μ
  let B := fun t : ℂ => Ring.inverse (L t) (t • m)
  refine ⟨B,fun t ht => ?_⟩
  have hh : IsUnit (L t) := isUnit_one_sub_of_norm_lt_one (by
    rw [norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht) (hA.trans_lt hT))
  have hs : L t (B t) = t • m := by
    rw [show L t (B t) = (L t * Ring.inverse (L t)) (t • m) from rfl,
      Ring.mul_inverse_cancel _ hh]
    rfl
  change B t - t • A (B t) = t • m at hs
  have he : B t = t • m + t • A (B t) := sub_eq_iff_eq_add.mp hs
  have hsource : Source T (t • μ) (t • μ) (B t) := by
    filter_upwards [Lp.coeFn_add (t • m) (t • A (B t)),Lp.coeFn_smul t m,
      Lp.coeFn_smul t (A (B t)),(d.mem p).coeFn_toLp,hv (B t)] with z hz hm h' hm' hv'
    calc
      B t z = (t • m + t • A (B t)) z := by rw [← he]
      _ = _ := by
        change m z = μ z at hm'
        rw [hz,Pi.add_apply,hm,h',Pi.smul_apply,Pi.smul_apply,hm',hv']
        simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨?_,hsource,?_⟩
  · have hl : DifferentiableAt ℂ L t := by unfold L; fun_prop
    exact ((differentiableAt_inverse hh).comp _ hl).clm_apply
      (show DifferentiableAt ℂ (fun w : ℂ => w • m) t by fun_prop)
  · filter_upwards [hsource,d.outside] with z hz h' using fun h => by
      rw [hz]; simp [h' h]

/-- Pointwise holomorphic parameter dependence on the open unit disk with
continuity up to its boundary. The support and bound are uniform. -/
theorem holomorphic_motion {A : ℂ → ℂ → ℂ} (hk : k < 1) (d : Data μ k R)
    (hs : ∀ t : ℂ, ‖t‖ ≤ 1 → ∃ p u v, 2 ≤ p ∧ Solution (t • μ) p (A t) u v) (x : ℂ) :
    DifferentiableOn ℂ (fun t => A t x) (closedBall 0 1) := by
  obtain ⟨p,q,C,hp,ht,hq,hc,hn,hB⟩ := beurling_exponent hk
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'.le⟩
  let T := beurlingLp (F:=ℂ) p hp' ht
  have hT : (k:ℝ) * ‖T‖ < 1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hB inferInstance) k.2) (by exact_mod_cast hn)
  obtain ⟨B,hb⟩ := analytic_source d T hT
  obtain ⟨L,hL⟩ := point_functional (p:=p) hq R x
  have he : EqOn (fun t => A t x) (fun t => x + L (B t)) (closedBall (0:ℂ) 1) := by
    intro t ht'
    have hm := mem_closedBall_zero_iff.mp ht'
    obtain ⟨_,u,v,hl,h⟩ := hs t hm
    obtain ⟨_,he,ho⟩ := hb t hm
    have h' := (principal_of_source hp' ht hq (disk_data d hm) _ he).1
    change A t x = x + L (B t)
    rw [(solution_unique hk (disk_data d hm) hl hp.le h h').1,hL _ ho]
    rfl
  apply DifferentiableOn.congr _ he
  exact fun t ht' => (differentiableAt_const x |>.add
    (L.differentiableAt.comp t (hb t (mem_closedBall_zero_iff.mp ht')).1)).differentiableWithinAt

end LeanLibrary.Tuning
