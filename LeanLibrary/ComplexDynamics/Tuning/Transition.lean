module

public import LeanLibrary.ComplexDynamics.Tuning.Coefficient

/-! Cancellation of a common complex structure on a compact set of arbitrary area. -/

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

theorem compose_energy {L : Set ℂ} (hl : IsCompact L) (hk : IsCompact K)
    (hf : QCOn L f) (hg : QCOn K g) (hm : MapsTo f L K) :
    ∃ T : Opens ℂ, L ⊆ T ∧ ContinuousOn (g ∘ f) T ∧
      HasWeakFDerivOn volume T (g ∘ f) (pull f (fderiv ℝ f) (fderiv ℝ g)) ∧
      MemLp (pull f (fderiv ℝ f) (fderiv ℝ g)) 2 (volume.restrict T) := by
  obtain ⟨V,D,k,hv,hc,hj,hf,he,hn,hd⟩ := hf
  obtain ⟨O,A,_,hO,hg',_,hw,ha,_,hr⟩ := hg
  have heq : A =ᵐ[volume.restrict (O : Set ℂ)] fderiv ℝ g :=
    hr.mono fun _ hz => hz.1.fderiv.symm
  have heq' : D =ᵐ[volume.restrict (V : Set ℂ)] fderiv ℝ f :=
    hd.mono fun _ hz => hz.1.fderiv.symm
  have hd' : DistortionOn f (fderiv ℝ f) V k := by
    filter_upwards [hd,heq'] with z hz hz'
    rw [← hz']
    exact hz
  obtain ⟨u,hu,hu',huo,hbu⟩ := exists_open_between_and_isCompact_closure hk O.isOpen hO
  obtain ⟨w,hw',hwk,hwu,_⟩ := exists_open_between_and_isCompact_closure hk hu hu'
  obtain ⟨t,ht,htl,htv,hbt⟩ := exists_open_between_and_isCompact_closure hl
    (hc.isOpen_inter_preimage V.isOpen hw') (fun z hz => ⟨hv hz,hwk (hm hz)⟩)
  let T : Opens ℂ := ⟨t,ht⟩
  let W : Opens ℂ := ⟨w,hw'⟩
  let U : Opens ℂ := ⟨u,hu⟩
  have htv' : T ≤ V := fun z hz => (htv (subset_closure hz)).1
  have htu : MapsTo f T W := fun z hz => (htv (subset_closure hz)).2
  have huo' : U ≤ O := subset_closure.trans huo
  refine ⟨T,htl,hg'.comp (hc.mono htv')
    (htu.mono_right (subset_closure.trans (hwu.trans huo'))),?_⟩
  exact weak_chain hn (ae_restrict_of_ae_restrict_of_subset htv' hd') (hj.mono htv')
    (hc.mono htv') htu (hbt.isBounded.subset subset_closure) ((hf.congr_ae_deriv heq').mono htv')
    ((he.ae_eq heq').mono_measure (Measure.restrict_mono htv' le_rfl)) (hg'.mono huo)
    ((hw.congr_ae_deriv heq).mono huo') ((ha.ae_eq heq).mono_measure (Measure.restrict_mono huo' le_rfl))
    (measurable_fderiv ℝ g) (hbu.isBounded.subset subset_closure) hwu

theorem solution_transition (hg : PlaneQC G) (hk : k < 1)
    (hd : Data (coefficient K G) k R) (hp : 2 ≤ p)
    (hs : Solution (coefficient K G) p H u v) (hc : IsCompact K) :
    TraceOn (centered H '' K) ((centered H).symm.trans G) := by
  have hh := center_plane (plane_of_solution hs hd hk hp)
  have hl := hc.image (centered H).continuous
  have hm : MapsTo (centered H).symm (centered H '' K) K :=
    by rintro _ ⟨z,hz,rfl⟩; simpa using hz
  obtain ⟨T,ht,he,hw,ha⟩ := compose_energy hl hc (hh.local_bounds hl.isBounded).2
    (hg.local_bounds hc.isBounded).1 hm
  refine ⟨T,_,ht,he,hw,ha,?_⟩
  have hq : QuasiMeasurePreserving (centered H).symm volume volume :=
    (hs.both_directions hd hk hp).2.comp (measurePreserving_add_right volume (- -H 0)).quasiMeasurePreserving
  obtain ⟨_,_,_,_,hG⟩ := coefficient_data hg hc
  have hD := (hh.local_bounds hl.isBounded).2
  obtain ⟨V,D,_,hv,_,_,_,_,_,hi⟩ := hD
  filter_upwards [ae_restrict_of_ae (hq.ae hG),ae_restrict_of_ae (hq.ae (hs.distortion hk hd hp)),
    ae_restrict_of_ae (hq.ae hs.equation),ae_restrict_of_ae_restrict_of_subset hv hi,
    ae_restrict_mem hl.measurableSet] with z hG' hA hB hI hz
  obtain ⟨h₁,h₂⟩ := hG' (hm hz)
  have h₃ := hA.1.sub_const (H 0)
  rw [hB] at h₃
  have hcomp := h₃.comp z hI.1
  change HasFDerivAt (centered H ∘ (centered H).symm) _ z at hcomp
  rw [show (centered H ∘ (centered H).symm) = id from funext (centered H).apply_symm_apply] at hcomp
  unfold pull
  rw [hI.1.fderiv,h₁.fderiv,← h₂]
  exact same_structure (hcomp.unique (hasFDerivAt_id _))

end LeanLibrary.Tuning
