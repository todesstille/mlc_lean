module

public import LeanLibrary.ComplexDynamics.Beltrami.Exterior
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule

/-! Solving for the logarithm of the conformal derivative in the C¹ case. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

def dz (μ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((fderiv ℝ μ z) 1 - I * (fderiv ℝ μ z) I) / 2

theorem solve_log (hk : k < 1) (hm : ContDiff ℝ 1 μ) (hc : HasCompactSupport μ)
    (hb : ∀ z, ‖μ z‖ ≤ (k:ℝ)) :
    ∃ (g u v : ℂ → ℂ), Continuous g ∧ Tendsto g (cobounded ℂ) (𝓝 0) ∧
      HasWeakFDerivOn volume ⊤ g (fun z => wirtingerPartsCLM (u z) (v z)) ∧
      ∀ z, v z = dz μ z + μ z * u z := by
  obtain ⟨p,q,C,hp,ht,hq,hc',hn,hB⟩ := beurling_exponent hk
  have hp' : 1 < p := lt_trans (by norm_num) hp
  have : Fact (1 ≤ p) := ⟨hp'.le⟩
  let T := beurlingLp (F:=ℂ) p hp' ht
  have hT : ‖T‖ ≤ C := hB inferInstance
  have hd : HasCompactSupport (dz μ) := (hc.fderiv ℝ).comp_left
    (g:=fun A : ℂ →L[ℝ] ℂ => (A 1 - I*A I)/2) (by simp)
  have he : Continuous (dz μ) := by
    have hj := hm.continuous_fderiv one_ne_zero
    unfold dz
    fun_prop
  obtain ⟨h,hs,_,_⟩ := solve_source T hT hn hm.continuous.aestronglyMeasurable
    (.of_forall hb) (he.memLp_of_hasCompactSupport hd)
  let u := T h
  let v : ℂ → ℂ := dz μ + μ * (u : ℂ → ℂ)
  have hv : (h : ℂ → ℂ) =ᵐ[volume] v := hs
  have hl := (Lp.memLp h).ae_eq hv
  have hvc : HasCompactSupport v := hd.add hc.mul_right
  obtain ⟨R,hr⟩ := hvc.isCompact.isBounded.subset_closedBall 0
  have hr' := (subset_tsupport v).trans hr
  have : IsFiniteMeasure (volume.restrict (closedBall (0:ℂ) R)) :=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : Integrable v := by
    have h' : (closedBall 0 R).indicator v = v := indicator_eq_self.mpr hr'
    exact h' ▸ (integrable_indicator_iff measurableSet_closedBall).mpr
      (show IntegrableOn v _ volume from (hl.restrict _).integrable hp'.le)
  refine ⟨cauchyTransform v,u,v,continuous_cauchyTransform_of_memLp hq hl hr',
    hvc.tendsto_cauchyTransform_cobounded hi,?_,fun _ => rfl⟩
  have hh : hl.toLp v = h := Lp.ext (hl.coeFn_toLp.trans hv.symm)
  simpa only [hh] using hasWeakFDerivOn_cauchyTransform_of_memLp hp' ht hl hr' ⊤

/-- Chain and product rule for a C¹ function times the exponential of
a continuous Sobolev function. -/
theorem weak_exp_product {g m : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}
    (hm : ContDiff ℝ 1 m) (hg : Continuous g) (hw : HasWeakFDerivOn volume ⊤ g D) (b : ℂ) :
    HasWeakFDerivOn volume ⊤ (fun z => m z * Complex.exp (g z) - b)
      (fun z => m z • (Complex.exp (g z) • D z) + Complex.exp (g z) • fderiv ℝ m z) := by
  let A (p : ℂ × ℂ) := m p.1 * Complex.exp p.2 - b
  have hA : ContDiff ℝ 1 A := ((hm.comp contDiff_fst).mul
    (Complex.contDiff_exp.comp contDiff_snd)).sub contDiff_const
  apply (hw.contDiffOn_comp_graph hg.continuousOn isOpen_univ hA.contDiffOn
    (fun _ _ => mem_univ _)).congr_ae_deriv
  refine .of_forall fun z => ?_
  have hd : HasFDerivAt A _ (z,g z) :=
    (((hm.differentiable one_ne_zero z).hasFDerivAt.comp (z,g z) hasFDerivAt_fst).mul
      hasFDerivAt_snd.cexp).sub_const b
  dsimp only
  rw [hd.fderiv]
  rfl

/-- The equation for g makes exp(g) dz + μ exp(g) dż closed.
This computation uses only weak first derivatives of g. -/
theorem logarithmic_form {g : ℂ → ℂ} (hm : ContDiff ℝ 1 μ) (hc : HasCompactSupport μ)
    (hg : Continuous g) (ht : Tendsto g (cobounded ℂ) (𝓝 0))
    (hw : HasWeakFDerivOn volume ⊤ g (fun z => wirtingerPartsCLM (u z) (v z)))
    (he : ∀ z, v z = dz μ z + μ z * u z) :
    HasWeakFDerivOn volume ⊤ (cauchyTransform (μ * (Complex.exp ∘ g)))
      (fun z => wirtingerPartsCLM (Complex.exp (g z) - 1) (μ z * Complex.exp (g z))) := by
  let a := fun z => Complex.exp (g z) - 1
  let b := μ * (Complex.exp ∘ g)
  have hc' : HasCompactSupport b := hc.mul_right
  obtain ⟨R,hr⟩ := hc'.isCompact.isBounded.subset_closedBall 0
  have hb := weak_exp_product hm hg hw 0
  simp only [sub_zero] at hb
  have hd := weak_exp_product (m:=fun z => 1 + μ z) (contDiff_const.add hm) hg hw 1
  have ha : Tendsto a (cobounded ℂ) (𝓝 0) := by
    simpa only [a,comp_apply,Complex.exp_zero,sub_self] using
      ((Complex.continuous_exp.tendsto 0).comp ht).sub_const 1
  refine integrate_closed (a:=a) (b:=b) ((Complex.continuous_exp.comp hg).sub continuous_const)
    (hm.continuous.mul (Complex.continuous_exp.comp hg)) ha ((subset_tsupport b).trans hr)
    (hb.hasWeakLineDerivOn 1) ?_
  apply (hd.hasWeakConjWirtingerDerivOn.congr_ae ?_).congr_ae_deriv
  · refine .of_forall fun z => ?_
    simp only [fderiv_const_add,add_apply,smul_apply,wirtingerPartsCLM_apply,smul_eq_mul,
      map_one,Complex.conj_I,one_mul,he,dz]
    linear_combination ((1 + μ z) * Complex.exp (g z) * (u z - (((fderiv ℝ μ z) 1 - I*(fderiv ℝ μ z) I)/2 + μ z * u z))/2) *
      Complex.I_mul_I
  · exact .of_forall fun z => by simp only [a,b,Pi.add_apply,Pi.mul_apply,comp_apply]; ring

end LeanLibrary.Beltrami
