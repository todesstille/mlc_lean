module

public import LeanLibrary.ComplexDynamics.Beltrami.Transport

/-! The inverse solves a Beltrami equation with the same bound, by cancellation and Liouville. -/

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

theorem Solution.energy (h : Solution μ p F u v) (hp : 2 ≤ p)
    {S : Set ℂ} (hb : Bornology.IsBounded S) :
    MemLp (fun z => wirtingerPartsCLM (1 + u z) (v z)) 2 (volume.restrict S) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (h.local_mem hb).mono_exponent hp

theorem Solution.chain (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) (g : Solution ν q G a b) (hq : 2 ≤ q)
    {A : ℂ → ℂ →L[ℝ] ℂ} (hc : Measurable A)
    (heq : (fun z => wirtingerPartsCLM (1 + a z) (b z)) =ᵐ[volume] A)
    {V : Opens ℂ} (hv : Bornology.IsBounded (V : Set ℂ)) :
    HasWeakFDerivOn volume V (G ∘ H)
      (pull H (fun z => wirtingerPartsCLM (1 + u z) (v z)) A) := by
  obtain ⟨r,hr⟩ := (hv.isCompact_closure.image h.continuous).isBounded.subset_ball 0
  let W : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  let U : Opens ℂ := ⟨ball 0 (r+1),isOpen_ball⟩
  have hb : Bornology.IsBounded (U : Set ℂ) := isBounded_ball
  have hwu : closure (W : Set ℂ) ⊆ U :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (lt_add_one _))
  have hmap : MapsTo H V W := fun z hz => hr (mem_image_of_mem H (subset_closure hz))
  have hk' : (k:ℝ) < 1 := by exact_mod_cast hk
  have hd : DistortionOn H (fun z => wirtingerPartsCLM (1 + u z) (v z)) V ((1+(k:ℝ))/(1-k)) := by
    filter_upwards [ae_restrict_of_ae (h.distortion hk d hp)] with z hz
    exact ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))⟩
  exact (weak_chain (by positivity) hd H.injective.injOn
    h.continuous.continuousOn hmap hv (h.weak V) (h.energy hp hv) g.continuous.continuousOn
    ((g.weak U).congr_ae_deriv heq.restrict) ((g.energy hq hb).ae_eq heq.restrict)
    (show Measurable A from hc) hb hwu).1

theorem Solution.cancel (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) (g : Solution ν q G a b) (hq : 2 ≤ q) (hm : Measurable ν)
    (he : ∀ᵐ z ∂volume, ν (H z) * conj (1 + u z) = -v z) :
    G = ⇑H.symm := by
  obtain ⟨c,hc,heq⟩ := g.borel_parts hm
  let A (z : ℂ) := wirtingerPartsCLM (c z) (ν z * c z)
  have hc' : Continuous (G ∘ H) := g.continuous.comp h.continuous
  have hol : Differentiable ℂ (G ∘ H) := by
    intro x
    let V : Opens ℂ := ⟨ball x 1,isOpen_ball⟩
    have hv : Bornology.IsBounded (V : Set ℂ) := isBounded_ball
    have hchain := h.chain d hk hp g hq (show Measurable A from hc) heq hv
    have hbar : HasWeakConjWirtingerDerivOn volume V (G ∘ H) 0 := by
      apply hchain.hasWeakConjWirtingerDerivOn.congr_ae_deriv
      filter_upwards [ae_restrict_of_ae he] with z hz
      simp only [pull,A,smul_eq_mul,cancel_parts (c (H z)) hz,mul_zero,Pi.zero_apply]
    have hx : x ∈ V := mem_ball_self one_pos
    exact (hbar.differentiableOn hc'.continuousOn).differentiableAt (V.isOpen.mem_nhds hx)
  have ht := g.infinity
  have hs := h.infinity
  rw [cobounded_eq_cocompact] at ht hs
  have hl : Tendsto (G ∘ H - id) (cocompact ℂ) (𝓝 0) := by
    have hu := (ht.comp (isProperMap_iff_tendsto_cocompact.mp H.isProperMap).2).add hs
    simpa [comp_def,Pi.sub_def] using hu
  have hid := (hol.sub differentiable_id).eq_const_of_tendsto_cocompact hl
  funext z
  simpa using sub_eq_zero.mp (congrFun hid (H.symm z))

/-- No differentiability or preservation of null sets by the inverse is assumed. -/
theorem Solution.reciprocal (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) :
    ∃ (ν : ℂ → ℂ) (M : ℝ), Measurable ν ∧ Data ν k M ∧ (∀ z, ‖ν z‖ ≤ (k:ℝ)) ∧
      support ν ⊆ H '' closedBall 0 R ∧
      (∀ᵐ z ∂volume, ν (H z) * conj (1 + u z) = -v z) ∧
      ∃ (q : ℝ≥0∞) (a b : ℂ → ℂ), 2 < q ∧ q ≠ ∞ ∧ Solution ν q H.symm a b := by
  obtain ⟨ν,M,hm,hd,hb,hs,he⟩ := h.transport d
  obtain ⟨q,_,_,hq,ht,_,_,_,hr⟩ := principal_exists hk
  obtain ⟨G,a,b,g,_⟩ := hr hd
  rw [h.cancel d hk hp g hq.le hm he] at g
  exact ⟨ν,M,hm,hd,hb,hs,he,q,a,b,hq,ht,g⟩

theorem Solution.inverse_qcOn (h : Solution μ p H u v) (d : Data μ k R) (hk : k < 1)
    (hp : 2 ≤ p) {K : Set ℂ} (hK : Bornology.IsBounded K) : QCOn K H.symm := by
  obtain ⟨_,_,_,hd,_,_,_,_,_,_,hq,_,hg⟩ := h.reciprocal d hk hp
  exact hg.qcOn hk hd hq.le hK

end LeanLibrary.Beltrami
