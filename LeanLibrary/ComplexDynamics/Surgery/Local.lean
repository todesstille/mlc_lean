module

public import LeanLibrary.ComplexDynamics.Surgery.Pullback

/-! Local energy and weak composition on the regular part of a branched covering. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

variable {D A : ℂ → ℂ →L[ℝ] ℂ} {x : ℂ}

def EnergyAt (g : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (x : ℂ) : Prop :=
  ∃ V : Opens ℂ, x ∈ V ∧ IsBounded (V : Set ℂ) ∧ HasWeakFDerivOn volume V g D ∧
    MemLp D 2 (volume.restrict V)

def RegularAt (g : ℂ → ℂ) (D : ℂ → ℂ →L[ℝ] ℂ) (x : ℂ) : Prop :=
  ∃ (V : Opens ℂ) (C : ℝ), x ∈ V ∧ IsBounded (V : Set ℂ) ∧ InjOn g V ∧
    HasWeakFDerivOn volume V g D ∧ MemLp D 2 (volume.restrict V) ∧
    0 ≤ C ∧ DistortionOn g D V C

theorem RegularAt.chain (hg : RegularAt g D x) (hc : Continuous g) (hf : Continuous f)
    (hA : Measurable A) (ho : EnergyAt f A (g x)) :
    EnergyAt (f ∘ g) (pull g D A) x := by
  obtain ⟨V,C,hx,hb,hi,hw,hm,hC,hd⟩ := hg
  obtain ⟨U,hu,hbu,hwu,hmu⟩ := ho
  obtain ⟨w,h₁,h₂,h₃,_⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=g x)) U.isOpen (singleton_subset_iff.mpr hu)
  let W : Opens ℂ := ⟨w,h₁⟩
  let T : Opens ℂ := ⟨(V : Set ℂ) ∩ g ⁻¹' w,V.isOpen.inter (h₁.preimage hc)⟩
  have ht : T ≤ V := inter_subset_left
  have ht' : IsBounded (T : Set ℂ) := hb.subset ht
  have hx' : x ∈ T := ⟨hx,h₂ (mem_singleton _)⟩
  have hmap : MapsTo g T W := fun _ h => h.2
  exact ⟨T,hx',ht',weak_chain hC (ae_restrict_of_ae_restrict_of_subset ht hd) (hi.mono ht)
    hc.continuousOn hmap ht' (hw.mono ht) (hm.mono_measure (Measure.restrict_mono ht le_rfl))
    hf.continuousOn hwu hmu hA hbu h₃⟩

theorem energy_of_solution (h : Solution μ p f u v) (hp : 2 ≤ p)
    (he : (fun z => wirtingerPartsCLM (1 + u z) (v z)) =ᵐ[volume] A) (x : ℂ) :
    EnergyAt f A x :=
  ⟨⟨ball x 1,isOpen_ball⟩,mem_ball_self one_pos,isBounded_ball,
    (h.weak _).congr_ae_deriv he.restrict,(h.energy hp isBounded_ball).ae_eq he.restrict⟩

theorem regular_of_solution (h : Solution μ p H u v) (hp : 2 ≤ p) (hk : k < 1)
    (d : Data μ k R) (x : ℂ) :
    RegularAt H (fun z => wirtingerPartsCLM (1 + u z) (v z)) x := by
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  obtain ⟨V,hx,hb,hw,hm⟩ := energy_of_solution h hp .rfl x
  refine ⟨V,(1+(k:ℝ))/(1-k),hx,hb,H.injective.injOn,hw,hm,by positivity,?_⟩
  filter_upwards [ae_restrict_of_ae (h.distortion hk d hp)] with z hz
  exact ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))⟩

theorem EnergyAt.holomorphic (h : EnergyAt g D x) (hc : Continuous g)
    (he : ∀ᵐ z ∂volume, D z 1 + I * D z I = 0) : DifferentiableAt ℂ g x := by
  obtain ⟨V,hx,_,hw,_⟩ := h
  have hh : HasWeakConjWirtingerDerivOn volume V g 0 := by
    refine hw.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae he] with z hz
    simp only [smul_eq_mul,hz,mul_zero,Pi.zero_apply]
  exact (hh.differentiableOn hc.continuousOn).differentiableAt (V.isOpen.mem_nhds hx)

end LeanLibrary.Surgery
