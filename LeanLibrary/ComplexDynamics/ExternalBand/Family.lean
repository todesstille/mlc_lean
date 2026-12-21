module

public import LeanLibrary.ComplexDynamics.ExternalBand.Links

/-! ExternalBand — Family. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ExternalBand

open Complex Function Set Filter Metric Topology

variable {f g ψ π₀ τ : ℂ → ℂ} {S T U V : Set ℂ} {a L : ℂ} {n : ℕ}

variable {F Ψ : ℂ → ℂ → ℂ} {A : Set ℂ}

/-- The two variables are the parameter and the complex external
coordinate. No lower bound is imposed on the transverse width. -/
structure Family (F : ℂ → ℂ → ℂ) (L : ℂ) (A S : Set ℂ) (Ψ : ℂ → ℂ → ℂ) : Prop where
  regular : ∀ p ∈ A, ∀ z ∈ S, ∀ᶠ r : ℂ × ℂ in 𝓝 (p,z),
    ContinuousAt (uncurry Ψ) r ∧ AnalyticAt ℂ (Ψ r.1) r.2 ∧
      AnalyticAt ℂ (fun u => Ψ u r.2) r.1
  law : ∀ p ∈ A, ∀ z ∈ S, L*z ∈ S → ∀ᶠ r : ℂ × ℂ in 𝓝 (p,z),
    F r.1 (Ψ r.1 r.2) = Ψ r.1 (L*r.2)

theorem Family.slice (h : Family F L A S Ψ) {p : ℂ} (hp : p ∈ A) :
    Chart (F p) L S (Ψ p) := by
  refine ⟨fun z hz => (h.regular p hp z hz).self_of_nhds.2.1,fun z hz hw => ?_⟩
  have hc : Continuous (fun w : ℂ => (p,w)) := continuous_const.prodMk continuous_id
  exact (hc.tendsto z).eventually (h.law p hp z hz hw)

/-- One product neighborhood for an entire compact family. Any open
side condition in the product may be retained, e.g. avoidance of a
closed set or a strict bound on an analytic readout. -/
theorem Family.thicken (h : Family F L A S Ψ) (ha : IsCompact A) (hs : IsCompact S)
    {U₀ : Set (ℂ × ℂ)} (hu : IsOpen U₀) (hU : A ×ˢ S ⊆ U₀) :
    ∃ B T, IsOpen B ∧ IsOpen T ∧ A ⊆ B ∧ S ⊆ T ∧ B ×ˢ T ⊆ U₀ ∧ Family F L B T Ψ := by
  let d := fun r : ℂ × ℂ => (r.1,L*r.2)
  let R := {w : ℂ × ℂ | ∀ᶠ r : ℂ × ℂ in 𝓝 w,
    ContinuousAt (uncurry Ψ) r ∧ AnalyticAt ℂ (Ψ r.1) r.2 ∧
      AnalyticAt ℂ (fun u => Ψ u r.2) r.1}
  have hr : IsOpen R := isOpen_setOfPred_eventually_nhds
  have hd : Continuous d := by unfold d;fun_prop
  obtain ⟨V,hv,hv',he⟩ := open_law (p := fun r : ℂ × ℂ =>
      F r.1 (Ψ r.1 r.2) = Ψ r.1 (L*r.2)) (ha.prod hs) hd
      (fun r hx hy => h.law r.1 hx.1 r.2 hx.2 hy.2)
  obtain ⟨B,T,hb,ht,hb',ht',hbt⟩ :=
    generalized_tube_lemma ha hs (hu.inter (hr.inter hv)) (fun r hx =>
      ⟨hU hx,h.regular r.1 hx.1 r.2 hx.2,hv' hx⟩)
  have hm : B ×ˢ T ⊆ V := fun _ h' => (hbt h').2.2
  refine ⟨B,T,hb,ht,hb',ht',fun _ h' => (hbt h').1,
    fun _ hp _ hz => (hbt ⟨hp,hz⟩).2.1,?_⟩
  intro p hp z hz hw
  have h₁ : V ∈ 𝓝 (p,z) := hv.mem_nhds (hm ⟨hp,hz⟩)
  have h₂ : V ∈ 𝓝 (d (p,z)) := hv.mem_nhds (hm ⟨hp,hw⟩)
  filter_upwards [h₁,hd.continuousAt.preimage_mem_nhds h₂] with w hw₁ hw₂
  exact he w hw₁ hw₂

end LeanLibrary.ExternalBand
