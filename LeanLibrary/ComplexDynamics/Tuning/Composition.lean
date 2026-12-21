module

public import LeanLibrary.ComplexDynamics.Tuning.BoundaryRigidity
import TauCeti.Topology.Algebra.Module.Determinant

/-! Composition and null-set transport for plane quasiconformal charts. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

open LeanLibrary.ExteriorLogarithm
open Polynomial LeanLibrary.ExternalUniformization LeanLibrary.MilnorGeometry
open LeanLibrary.MarkedStraightening LeanLibrary.DirectMotion LeanLibrary.CanonicalRays
open LeanLibrary.HyperbolicComponents LeanLibrary.PrimitiveParameter

variable {c d t : ℂ} {n : ℕ}

theorem inverse_plane (h : PlaneQC H) : PlaneQC H.symm := by
  obtain ⟨C,hC,hb⟩ := h.bound
  refine ⟨⟨C,hC,fun K hk => (hb K hk).symm⟩,?_⟩
  intro K x hx
  obtain ⟨U,l,hu,hi,hc,he⟩ := h.direct (H.symm '' K) (H.symm x) (mem_image_of_mem _ hx)
  have hm : MapsTo H.symm (H.symm ⁻¹' U ∩ Kᶜ) (U ∩ (H.symm '' K)ᶜ) :=
    fun z hz => ⟨hz.1,fun h' => hz.2 (H.symm.injective.mem_set_image.mp h')⟩
  refine ⟨_,fun z => -l (H.symm z),hu.preimage H.symm.continuous,
    fun z hz => hi (mem_image_of_mem _ hz),(hc.comp H.symm.continuous.continuousOn hm).neg,?_⟩
  intro z hz
  rw [Complex.exp_neg,he _ (hm hz),H.apply_symm_apply,H.apply_symm_apply,inv_div]

theorem maps_null (h : PlaneQC H) (hv : volume K = 0) : volume (H '' K) = 0 := by
  obtain ⟨k,hk,hf⟩ := local_factor h
  have hh (n : ℕ) (hn : 0 < n) :
      volume (H '' (K ∩ ball (0:ℂ) n)) = 0 := by
    let a : ℂ := n
    have ha : a ≠ 0 := by unfold a; exact_mod_cast hn.ne'
    obtain ⟨G,μ,p,u,v,d,hp,hs,hi⟩ := hf 0 a ha
    let L := (fun z => z / a) '' (K ∩ ball 0 n)
    have hl : L ⊆ ball 0 1 := by
      rintro _ ⟨z,hz,rfl⟩
      rw [mem_ball_zero_iff,norm_div,div_lt_one (norm_pos_iff.mpr ha)]
      simpa only [a,Complex.norm_natCast] using mem_ball_zero_iff.mp hz.2
    have hv' : volume L = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (by fun_prop) (measure_mono_null inter_subset_left hv)
    have hg : volume (G '' L) = 0 := by
      rw [G.image_eq_preimage_symm]
      exact (hs.both_directions d hk hp).2.preimage_null hv'
    apply measure_mono_null _
      (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((hi.mono (image_mono hl)).restrictScalars ℝ) hg)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,mem_image_of_mem G (show z/a ∈ L from mem_image_of_mem _ hz),
      by simp [zoom,mul_div_cancel₀ _ ha]⟩
  refine measure_mono_null ?_ (measure_iUnion_null (fun n => hh (n+1) (Nat.succ_pos _)))
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact mem_iUnion.mpr ⟨n,mem_image_of_mem H ⟨hz,mem_ball_zero_iff.mpr
    (hn.trans (by exact_mod_cast Nat.lt_succ_self n))⟩⟩

theorem nonsingular (h : PlaneQC H) : QuasiMeasurePreserving H volume volume := by
  refine ⟨H.continuous.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro N hN hn
  rw [Measure.map_apply H.continuous.measurable hN]
  simpa only [H.symm.image_eq_preimage_symm,Homeomorph.symm_symm] using maps_null (inverse_plane h) hn

def Bound (H : ℂ ≃ₜ ℂ) (C : ℝ) :=
  ∀ K : Set ℂ, IsBounded K → Surgery.Controlled C K H

theorem classical_bound (h : Bound H C) :
    ∀ᵐ z ∂volume, HasFDerivAt (⇑H) (fderiv ℝ H z) z ∧
      ‖fderiv ℝ H z‖ ^ 2 ≤ C * |(fderiv ℝ H z).det| := by
  have hh (n : ℕ) : ∀ᵐ z ∂volume, z ∈ ball (0:ℂ) n →
      HasFDerivAt (⇑H) (fderiv ℝ H z) z ∧ ‖fderiv ℝ H z‖ ^ 2 ≤ C * |(fderiv ℝ H z).det| := by
    obtain ⟨V,D,hi,_,_,_,_,_,hd⟩ := h (ball 0 n) isBounded_ball
    filter_upwards [(ae_restrict_iff' V.isOpen.measurableSet).mp hd] with z hz
    intro ht
    obtain ⟨hf,hs⟩ := hz (hi ht)
    rw [hf.fderiv]
    exact ⟨hf,hs⟩
  filter_upwards [ae_all_iff.mpr hh] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt ‖z‖
  exact hz n (mem_ball_zero_iff.mpr hn)

theorem compose_bound (hf : Bound H C) (hg : Bound G R) (hc : 1 ≤ C) (hr : 1 ≤ R)
    (hn : QuasiMeasurePreserving H volume volume) : Bound (H.trans G) (R*C) := by
  intro K hk
  have hl := hk.isCompact_closure
  have hm := hl.image H.continuous
  obtain ⟨T,ht,he,hw,ha⟩ := compose_energy hl hm (hf _ hl.isBounded).qc
    (hg _ hm.isBounded).qc (mapsTo_image H _)
  have hc' : 0 ≤ C := zero_le_one.trans hc
  have hr' : 0 ≤ R := zero_le_one.trans hr
  refine ⟨T,_,subset_closure.trans ht,he,(H.trans G).injective.injOn,hw,ha,
    mul_nonneg hr' hc',ae_restrict_of_ae ?_⟩
  filter_upwards [classical_bound hf,hn.ae (classical_bound hg)] with z hz hg'
  refine ⟨hg'.1.comp z hz.1,?_⟩
  simp only [pull,ContinuousLinearMap.det_comp,abs_mul]
  refine (pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_comp_le _ _) 2).trans ?_
  rw [mul_pow,mul_mul_mul_comm R C]
  exact mul_le_mul hg'.2 hz.2 (sq_nonneg _) (mul_nonneg hr' (abs_nonneg _))

theorem transition_plane (h : PlaneQC H) (g : PlaneQC G) : PlaneQC (H.symm.trans G) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨R,hR,hr⟩ := g.bound
  have h1 := compose_bound (H:=H.symm) (G:=G) (fun K hk => (hb K hk).2)
    (fun K hk => (hr K hk).1) hC hR (nonsingular (inverse_plane h))
  have h2 := compose_bound (H:=G.symm) (G:=H) (fun K hk => (hr K hk).2)
    (fun K hk => (hb K hk).1) hR hC (nonsingular (inverse_plane g))
  rw [mul_comm C R] at h2
  refine ⟨⟨R*C,one_le_mul_of_one_le_of_one_le hR hC,fun K hk => ⟨h1 K hk,h2 K hk⟩⟩,?_⟩
  intro K x hx
  have ht := direct_transition h g (mem_image_of_mem H.symm hx)
  rwa [H.apply_symm_apply,image_image,show (fun z => H (H.symm z)) = id from
    funext H.apply_symm_apply,image_id] at ht

end LeanLibrary.Tuning
