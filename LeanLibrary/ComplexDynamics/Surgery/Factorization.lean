module

public import LeanLibrary.ComplexDynamics.Surgery.Local

/-! Factorization of weak solutions by a principal homeomorphism. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Surgery

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity
open scoped ComplexConjugate Polynomial

variable {g f μ a b u v : ℂ → ℂ} {H : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

variable {D A : ℂ → ℂ →L[ℝ] ℂ} {x : ℂ}

theorem same_structure {a m c : ℂ} {B : ℂ →L[ℝ] ℂ}
    (hi : (wirtingerPartsCLM a (m*a)).comp B = ContinuousLinearMap.id ℝ ℂ) :
    let T := (wirtingerPartsCLM c (m*c)).comp B
    T 1 + I * T I = 0 := by
  have he (w : ℂ) : wirtingerPartsCLM a (m*a) (B w) = w := DFunLike.congr_fun hi w
  have ha : a ≠ 0 := by
    intro hz
    simpa [hz] using he 1
  have hh (w : ℂ) : wirtingerPartsCLM c (m*c) (B w) * a = w * c := by
    conv => rhs; lhs; rw [← he w]
    simp only [wirtingerPartsCLM_apply,smul_eq_mul]
    ring
  dsimp only [ContinuousLinearMap.comp_apply]
  apply mul_right_cancel₀ ha
  rw [add_mul,mul_assoc I,hh,hh,← mul_assoc,I_mul_I,one_mul,neg_one_mul,add_neg_cancel,zero_mul]

/-- The factor is holomorphic near any point of finite local energy where
the weak derivative has the prescribed complex structure almost everywhere.
There is no injectivity assumption on the numerator. -/
theorem factor (h : Solution μ p H u v) (hp : 2 ≤ p) (hk : k < 1)
    (d : Data μ k R) (hc : Continuous f) (hm : Measurable A)
    (hw : EnergyAt f A (H.symm x))
    (he : ∀ᵐ z ∂volume, ∃ c : ℂ, A z = wirtingerPartsCLM c (μ z * c)) :
    DifferentiableAt ℂ (f ∘ H.symm) x := by
  obtain ⟨ν,M,_,hd,_,_,_,q,a,b,hq,_,g⟩ := h.reciprocal d hk hp
  have hr := regular_of_solution g hq.le hk hd x
  apply (hr.chain g.continuous hc hm hw).holomorphic (hc.comp g.continuous)
  have ht := (h.both_directions d hk hp).2
  filter_upwards [ht.ae he,ht.ae (h.distortion hk d hp),ht.ae h.equation,
    g.distortion hk hd hq.le] with z h1 h2 h3 h4
  obtain ⟨c,hc'⟩ := h1
  have hi := h2.1.comp z h4.1
  rw [show (⇑H ∘ ⇑H.symm) = id from funext H.apply_symm_apply,h3] at hi
  simp only [pull,hc']
  exact same_structure (hi.unique (hasFDerivAt_id _))

theorem Invariant.compose (h : Invariant g a b μ) (c : ℂ → ℂ) (z : ℂ) :
    ∃ t : ℂ, (wirtingerPartsCLM (c (g z)) (μ (g z) * c (g z))).comp
      (wirtingerPartsCLM (a z) (b z)) = wirtingerPartsCLM t (μ z * t) := by
  refine ⟨(a z + μ (g z) * conj (b z)) * c (g z),?_⟩
  ext1 w
  rw [← mul_assoc (μ z),← h z]
  simp only [ContinuousLinearMap.comp_apply,wirtingerPartsCLM_apply,smul_eq_mul,map_add,
    map_mul,starRingEnd_self_apply]
  ring

theorem measurable_parts (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun z => wirtingerPartsCLM (a z) (b z)) := by
  simpa only [comp_def,wirtingerPartsL_apply] using
    (wirtingerPartsL (W:=ℂ)).continuous.measurable.comp (ha.prodMk hb)

theorem measurable_pull (hg : Measurable g) (hd : Measurable D) (ha : Measurable A) :
    Measurable (pull g D A) := by
  have hc : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (ℂ →L[ℝ] ℂ) => p.1.comp p.2) := by fun_prop
  exact hc.measurable.comp ((ha.comp hg).prodMk hd)

theorem Invariant.conjugate_at (hi : Invariant g a b μ) (hc : Continuous g)
    (ha : Measurable a) (hb : Measurable b) (hm : Measurable μ)
    (h : Solution μ p H u v) (hp : 2 ≤ p) (hk : k < 1) (d : Data μ k R)
    (hr : RegularAt g (fun z => wirtingerPartsCLM (a z) (b z)) (H.symm x)) :
    DifferentiableAt ℂ (H ∘ g ∘ H.symm) x := by
  obtain ⟨c,hc',he⟩ := h.borel_parts hm
  have hw := hr.chain hc h.continuous hc' (energy_of_solution h hp he _)
  exact factor h hp hk d (h.continuous.comp hc)
    (measurable_pull hc.measurable (measurable_parts ha hb) hc') hw (.of_forall (hi.compose c))

theorem remove_finite {S : Set ℂ} (hs : S.Finite) (hc : Continuous f)
    (hd : ∀ z ∉ S, DifferentiableAt ℂ f z) : Differentiable ℂ f := by
  intro z
  let V := (S \ {z})ᶜ
  have ho : IsOpen V := hs.sdiff.isClosed.isOpen_compl
  have hz : V ∈ 𝓝 z := ho.mem_nhds (by simp [V])
  have ha : DifferentiableOn ℂ f (V \ {z}) := fun w hw =>
    (hd w (fun h => hw.1 ⟨h,hw.2⟩)).differentiableWithinAt
  exact ((differentiableOn_compl_singleton_and_continuousAt_iff hz).mp
    ⟨ha,hc.continuousAt⟩).differentiableAt hz

end LeanLibrary.Surgery
