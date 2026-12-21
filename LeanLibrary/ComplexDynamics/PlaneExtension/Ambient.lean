module

public import LeanLibrary.ComplexDynamics.PlaneExtension.Derivative

/-! Global distortion on every bounded set, for the map and its inverse. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PlaneExtension

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

variable {f g h : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {K S V : Set ℂ} {L : ℝ≥0}
variable {x y z : ℂ} {A : ℂ →L[ℝ] ℂ}

theorem controlled (hh : LipschitzWith L H) (hi : LipschitzWith L H.symm)
    (hb : IsBounded K) : Controlled ((L:ℝ)^4) K H := by
  obtain ⟨r,hr⟩ := hb.subset_ball 0
  let V : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have : IsFiniteMeasure (volume.restrict (V : Set ℂ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hl : LocallyLipschitzOn (V : Set ℂ) H := hh.locallyLipschitz.locallyLipschitzOn
  refine ⟨V,fderiv ℝ H,hr,H.continuous.continuousOn,H.injective.injOn,
    hl.hasWeakFDerivOn_fderiv,MemLp.of_bound (measurable_fderiv ℝ H).aestronglyMeasurable
      (L:ℝ) (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hh),by positivity,?_⟩
  filter_upwards [ae_restrict_of_ae (hh.ae_differentiableAt (μ := volume))] with x hx
  refine ⟨hx.hasFDerivAt,distortion hx.hasFDerivAt hh ?_⟩
  intro u v
  simpa only [Homeomorph.symm_apply_apply] using hi.norm_sub_le (H u) (H v)

/-- Compactly supported bi-Lipschitz changes of coordinates. -/
structure Ambient (H : ℂ ≃ₜ ℂ) : Prop where
  bound : ∃ L : ℝ≥0, 1 ≤ L ∧ LipschitzWith L H ∧ LipschitzWith L H.symm
  outside : ∀ᶠ z in cobounded ℂ, H z = z

theorem Ambient.qc (h : Ambient H) : PlaneQC H := by
  obtain ⟨L,hl,hf,hg⟩ := h.bound
  have hb : (1:ℝ) ≤ L := by exact_mod_cast hl
  refine ⟨⟨_,one_le_pow₀ hb,fun _ hk => ⟨controlled hf hg hk,controlled hg hf hk⟩⟩,
    fun _ _ hx => direct_at_of_normalized hx H.continuous H.injective ?_⟩
  exact tendsto_const_nhds.congr' (h.outside.mono fun z hz => (sub_eq_zero.mpr hz).symm)

theorem Ambient.refl : Ambient (Homeomorph.refl ℂ) :=
  ⟨⟨1,le_rfl,LipschitzWith.id,LipschitzWith.id⟩,Eventually.of_forall fun _ => rfl⟩

theorem Ambient.symm (h : Ambient H) : Ambient H.symm := by
  obtain ⟨L,hl,hf,hg⟩ := h.bound
  refine ⟨⟨L,hl,hg,hf⟩,?_⟩
  filter_upwards [h.outside] with z hz
  exact H.symm_apply_eq.mpr hz.symm

theorem Ambient.trans (h : Ambient H) (g : Ambient G) : Ambient (H.trans G) := by
  obtain ⟨L,hl,hf,hg⟩ := h.bound
  obtain ⟨M,hm,hf',hg'⟩ := g.bound
  refine ⟨⟨M*L,one_le_mul_of_one_le_of_one_le hm hl,hf'.comp hf,?_⟩,?_⟩
  · rw [mul_comm];exact hg.comp hg'
  filter_upwards [h.outside,g.outside] with z hz hz'
  rw [Homeomorph.trans_apply,hz,hz']

end LeanLibrary.PlaneExtension
