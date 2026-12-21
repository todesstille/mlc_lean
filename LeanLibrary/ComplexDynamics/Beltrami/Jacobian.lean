module

public import LeanLibrary.ComplexDynamics.Beltrami.Reciprocal
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! Nonvanishing of the Jacobian and preservation of null sets in both directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Beltrami

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology
variable {μ F G u v a b : ℂ → ℂ} {k : ℝ≥0} {R : ℝ} {p q : ℝ≥0∞}

open scoped ComplexConjugate
open HybridRigidity
variable {H : ℂ ≃ₜ ℂ} {ν : ℂ → ℂ}

theorem Solution.strict (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) : ∀ᵐ z ∂volume, ‖v z‖ < ‖1 + u z‖ := by
  obtain ⟨ν,M,hm,_,_,_,_,q,a,b,hq,_,g⟩ := h.reciprocal d hk hp
  obtain ⟨c,hc,heq⟩ := g.borel_parts hm
  let A (z : ℂ) := wirtingerPartsCLM (c z) (ν z * c z)
  let D (z : ℂ) := wirtingerPartsCLM (1 + u z) (v z)
  have he (n : ℕ) : ∀ᵐ z ∂volume, z ∈ ball (0:ℂ) n →
      pull H D A z = ContinuousLinearMap.id ℝ ℂ := by
    let V : Opens ℂ := ⟨ball 0 n,isOpen_ball⟩
    have hc' : HasWeakFDerivOn volume V id (pull H D A) :=
      (h.chain d hk hp g hq.le hc heq (V:=V) isBounded_ball).congr_ae
        (.of_forall H.symm_apply_apply)
    have hid := hc'.ae_eq_fderiv (by
      rw [show fderiv ℝ (id : ℂ → ℂ) = fun _ => ContinuousLinearMap.id ℝ ℂ from funext fun _ => fderiv_id]
      exact continuousOn_const.locallyIntegrableOn V.isOpen.measurableSet)
      (fun _ _ => differentiableAt_id)
    apply (ae_restrict_iff' measurableSet_ball).mp
    filter_upwards [hid] with z hz
    exact hz.trans fderiv_id
  filter_upwards [ae_all_iff.mpr he,h.equation,d.bound] with z hz he' hb
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  have hh := DFunLike.congr_fun (hz n (mem_ball_zero_iff.mpr hn)) (1:ℂ)
  have ha : 1 + u z ≠ 0 := by
    intro ha
    simp [pull,D,he',ha] at hh
  rw [he',norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr ha) (hb.trans_lt (by exact_mod_cast hk))

theorem Solution.positive_jacobian (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) :
    ∀ᵐ z ∂volume, 0 < (fderiv ℝ H z).det := by
  filter_upwards [h.strict d hk hp,h.distortion hk d hp] with z hz hd
  rw [hd.1.fderiv,wirtinger_det]
  exact sub_pos.mpr (pow_lt_pow_left₀ hz (norm_nonneg _) (by norm_num))

/-- Pullbacks of exceptional sets are null. Apply the differentiable area
theorem to the inverse on just the image of the nondegenerate locus. -/
theorem Solution.quasiMeasurePreserving (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) : QuasiMeasurePreserving H volume volume := by
  refine ⟨H.continuous.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro N hN hn
  rw [Measure.map_apply H.continuous.measurable hN]
  let S := {w | DifferentiableAt ℝ H.symm w}
  have hd : DifferentiableOn ℝ H.symm (N ∩ S) := fun _ hz =>
    (show DifferentiableAt ℝ H.symm _ from hz.2).differentiableWithinAt
  have hn' := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hd
    (measure_mono_null inter_subset_left hn)
  have he : ∀ᵐ z ∂volume, z ∉ H.symm '' (N ∩ S) := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hn'
  suffices hh : ∀ᵐ z ∂volume, z ∉ H ⁻¹' N by simpa only [ae_iff,not_not,ofPred_mem_eq] using hh
  filter_upwards [he,h.strict d hk hp,h.distortion hk d hp] with z hz hs hD hmem
  apply hz
  refine ⟨H z,⟨hmem,?_⟩,H.symm_apply_apply z⟩
  obtain ⟨L,hL⟩ := parts_invertible hs
  have ht := hD.1
  rw [← hL] at ht
  have ht' : HasFDerivAt H (L : ℂ →L[ℝ] ℂ) (H.symm (H z)) := by simpa using ht
  exact (HasFDerivAt.of_local_left_inverse H.symm.continuous.continuousAt ht'
    (.of_forall H.apply_symm_apply)).differentiableAt

theorem Solution.both_directions (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) :
    QuasiMeasurePreserving H volume volume ∧
    QuasiMeasurePreserving H.symm volume volume := by
  obtain ⟨_,_,_,hd,_,_,_,_,_,_,hq,_,hg⟩ := h.reciprocal d hk hp
  exact ⟨h.quasiMeasurePreserving d hk hp,hg.quasiMeasurePreserving hd hk hq.le⟩

end LeanLibrary.Beltrami
