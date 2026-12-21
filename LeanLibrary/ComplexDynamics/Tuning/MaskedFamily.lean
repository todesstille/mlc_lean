module

public import LeanLibrary.ComplexDynamics.Tuning.AnalyticLift
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! Freezing the dependence on the parameter away from the critical locus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ComplexConjugate
open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery

namespace Variation

variable {a b c d t x y z : ℂ} {f g μ u v : ℂ → ℂ} {B D S K : Set ℂ}
  {F G : ℂ → ℂ → ℂ} {H L : ℂ ≃ₜ ℂ} {k : ℝ≥0} {R : ℝ} {p : ℝ≥0∞}

variable {φ : ℂ → ℂ}

/-- Only the variations of the holomorphic model are switched on by
the cutoff. In particular the entire base map is retained. -/
def masked (f φ : ℂ → ℂ) (G : ℂ → ℂ → ℂ) (c t z : ℂ) :=
  f z + φ z * (G t z - G c z)

theorem masked_smooth (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hg : ∀ p, AnalyticAt ℂ (uncurry G) p) :
    ContDiff ℝ 1 (uncurry (masked f φ G c)) := by
  have hh : ContDiff ℝ 1 (uncurry G) :=
    contDiff_iff_contDiffAt.mpr fun p => (hg p).contDiffAt.restrict_scalars _
  exact (hf.comp contDiff_snd).add ((hφ.comp contDiff_snd).mul
    (hh.sub ((slice_smooth hh c).comp contDiff_snd)))

theorem masked_deriv (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hg : ∀ p, AnalyticAt ℂ (uncurry G) p) (w : ℂ) :
    DifferentiableAt ℂ (fun a => fderiv ℝ (masked f φ G c a) z w) t := by
  let i := fun a : ℂ => (a,z)
  have hi : DifferentiableAt ℂ i t := differentiableAt_id.prodMk (differentiableAt_const _)
  have ha := hg (t,z)
  have hu := (ha.differentiableAt.comp t hi).sub_const (G c z)
  have hd := ((ha.fderiv.differentiableAt.comp t hi).clm_apply
    (differentiableAt_const ((0:ℂ),w))).sub_const (fderiv ℝ (G c) z w)
  have hs (a : ℂ) := ((hg (a,z)).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp z
    ((hasFDerivAt_const (𝕜:=ℝ) a z).prodMk (hasFDerivAt_id z))
  have hh : DifferentiableAt ℝ (G c) z := (hs c).differentiableAt
  apply ((differentiableAt_const (fderiv ℝ f z w)).add ((hd.const_mul (φ z)).add
    (hu.mul_const (fderiv ℝ φ z w)))).congr_of_eventuallyEq
  apply Eventually.of_forall
  intro a
  have h := (hf.differentiable one_ne_zero z).hasFDerivAt.add
    ((hφ.differentiable one_ne_zero z).hasFDerivAt.mul ((hs a).sub hh.hasFDerivAt))
  change fderiv ℝ (masked f φ G c a) z w = _
  have he : fderiv ℝ (masked f φ G c a) z = _ := h.fderiv
  rw [he]
  simp [ContinuousLinearMap.comp_apply,smul_eq_mul,i]

theorem masked_parts (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 1 φ)
    (hg : ∀ p, AnalyticAt ℂ (uncurry G) p) :
    DifferentiableAt ℂ (fun a => first (masked f φ G c a) z) t ∧
    DifferentiableAt ℂ (fun a => second (masked f φ G c a) z) t := by
  have hr := masked_deriv (z:=z) (c:=c) (t:=t) hf hφ hg 1
  have hi := (masked_deriv (z:=z) (c:=c) (t:=t) hf hφ hg (I • (1:ℂ))).const_smul I
  simp only [first,second,wirtingerDeriv_apply,conjWirtingerDeriv_apply]
  exact ⟨(hr.sub hi).const_smul (2:ℂ)⁻¹,(hr.add hi).const_smul (2:ℂ)⁻¹⟩

def dilatation (f : ℂ → ℂ) := second f / first f

theorem equation_of_bound (h : ∀ z, ‖second f z‖ ≤ (k:ℝ) * ‖first f z‖) (z : ℂ) :
    second f z = dilatation f z * first f z := by
  by_cases hn : first f z = 0
  · rw [hn,mul_zero]
    exact norm_le_zero_iff.mp (by simpa [hn] using h z)
  exact (div_mul_cancel₀ _ hn).symm

structure Modification (F A : ℂ → ℂ → ℂ) (c : ℂ) (B : Set ℂ) : Prop where
  smooth : ContDiff ℝ 1 (uncurry A)
  start : A c = F c
  fixed : ∀ t, EqOn (A t) (F c) Bᶜ
  parts : ∀ t z, DifferentiableAt ℂ (fun a => first (A a) z) t ∧
    DifferentiableAt ℂ (fun a => second (A a) z) t
  critical : ∀ z ∈ B, first (F c) z = 0 →
    uncurry F =ᶠ[𝓝 (c,z)] uncurry A ∧ ∀ᶠ w in 𝓝 z, ∀ t, second (A t) w = 0

/-- All branch points of a finite iterate are in its jointly holomorphic
part when the critical orbit stays inside. This is the only local input
used to move the critical values. -/
theorem modification (hb : IsCompact B) (hf : ContDiff ℝ 1 (F c))
    (hg : ∀ p, AnalyticAt ℂ (uncurry G) p)
    (hc : ∀ z ∈ B, first (F c) z = 0 →
      z ∈ interior B ∧ uncurry F =ᶠ[𝓝 (c,z)] uncurry G) :
    ∃ A, Modification F A c B := by
  let C := B ∩ {z | first (F c) z = 0}
  let U := interior B ∩ (fun z => (c,z)) ⁻¹' interior {p | uncurry F p = uncurry G p}
  have hk : IsCompact C := hb.inter_right (isClosed_eq (first_continuous hf) continuous_const)
  have ho : IsOpen U := isOpen_interior.inter (isOpen_interior.preimage
    (continuous_const.prodMk continuous_id))
  have hi : C ⊆ U := fun z hz => ⟨(hc z hz.1 hz.2).1,
    mem_interior_iff_mem_nhds.mpr (hc z hz.1 hz.2).2⟩
  obtain ⟨ψ,hψ,_,h₁,_,hs⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one ho hi
  let φ := Complex.ofReal ∘ ψ
  have hp : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hψ.of_le (by simp))
  let A := masked (F c) φ G c
  have ha (p : ℂ × ℂ) (h : ψ p.2 = 1) (he : F c p.2 = G c p.2) : A p.1 p.2 = G p.1 p.2 := by
    simp [A,masked,φ,h,he]
  refine ⟨A,masked_smooth hf hp hg,by ext1; simp [A,masked],?_,
    fun _ _ => masked_parts hf hp hg,?_⟩
  · intro t z hz
    have hh : ψ z = 0 := notMem_support.mp fun h => hz (interior_subset (hs (subset_closure h)).1)
    simp [A,masked,φ,hh]
  intro z hz hn
  have h₀ := (hc z hz hn).2
  have hbase : ∀ᶠ w in 𝓝 z, F c w = G c w :=
    (continuousAt_const.prodMk continuousAt_id : ContinuousAt (fun w => (c,w)) z).eventually h₀
  constructor
  · filter_upwards [h₀,continuousAt_snd.eventually (h₁ z ⟨hz,hn⟩),
      continuousAt_snd.eventually hbase] with p h h' h''
    exact h.trans (ha p h' h'').symm
  filter_upwards [(h₁ z ⟨hz,hn⟩).eventually_nhds,hbase.eventually_nhds] with w hw hw' t
  have hd : DifferentiableAt ℂ (G t) w :=
    (hg (t,w)).differentiableAt.comp w ((differentiableAt_const t).prodMk differentiableAt_id)
  exact second_zero (hd.congr_of_eventuallyEq ((hw.and hw').mono fun u hu => ha (t,u) hu.1 hu.2))

variable {A : ℂ → ℂ → ℂ}

theorem Modification.coefficients (h : Modification F A c B) (hb : IsCompact B)
    (hr : B ⊆ closedBall 0 R) (hk : k < 1)
    (hd : ∀ z, ‖second (F c) z‖ ≤ (k:ℝ) * ‖first (F c) z‖)
    (ho : ∀ z ∈ Bᶜ, second (F c) z = 0) :
    ∃ U k', c ∈ U ∧ Coefficients U (fun t => dilatation (A t)) k' R ∧
      ∀ t ∈ U, ∀ z, second (A t) z = dilatation (A t) z * first (A t) z := by
  obtain ⟨k',hl,hu⟩ := exists_between hk
  let Good := fun t z => (∀ s, second (A s) z = 0) ∨
    ‖second (A t) z‖ < (k':ℝ) * ‖first (A t) z‖
  have he : ∀ᶠ t in 𝓝 c, ∀ z ∈ B, Good t z := by
    apply compact_uniform (P:=fun p => Good p.1 p.2) hb
    intro z hz
    by_cases hn : first (F c) z = 0
    · exact (continuousAt_snd.eventually (h.critical z hz hn).2).mono fun _ hh => Or.inl hh
    obtain ⟨hf,hs⟩ := slice_continuous h.smooth
    have hh := hs.norm.continuousAt.eventually_lt
      (hf.norm.continuousAt.const_mul (k':ℝ)) (x₀:=(c,z)) (by
        dsimp only
        rw [h.start]
        exact (hd z).trans_lt (mul_lt_mul_of_pos_right (show (k:ℝ) < k' from hl)
          (norm_pos_iff.mpr hn)))
    exact hh.mono fun _ h => Or.inr h
  obtain ⟨U,hU,hU',hi⟩ := _root_.mem_nhds_iff.mp he
  have hf (z : ℂ) (hz : z ∉ B) (t : ℂ) : second (A t) z = 0 := by
    have he := (h.fixed t).eventuallyEq_of_mem (hb.isClosed.isOpen_compl.mem_nhds hz)
    simpa only [second,conjWirtingerDeriv_apply,he.fderiv_eq (𝕜:=ℝ)] using
      (show second (F c) z = 0 from ho z hz)
  have hg (t) (ht : t ∈ U) (z) : Good t z := by
    by_cases hz : z ∈ B
    · exact hU ht z hz
    exact Or.inl (hf z hz)
  have hle (t) (ht : t ∈ U) (z) : ‖second (A t) z‖ ≤ (k':ℝ) * ‖first (A t) z‖ := by
    rcases hg _ ht z with ho' | hh
    · rw [ho' t,norm_zero]; positivity
    exact hh.le
  have hbound (t) (ht : t ∈ U) (z) : ‖dilatation (A t) z‖ ≤ (k':ℝ) := by
    by_cases hn : first (A t) z = 0
    · simp [dilatation,hn]
    rw [dilatation,Pi.div_apply,norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)]
    exact hle _ ht _
  refine ⟨U,k',hi,⟨hU',hu,?_,hbound,?_⟩,fun _ ht => equation_of_bound (hle _ ht)⟩
  · intro z t ht
    rcases hg _ ht z with hh|hh
    · simp only [dilatation,Pi.div_apply,hh,zero_div]; exact differentiableWithinAt_const _
    have hn : first (A t) z ≠ 0 := fun h => by rw [h,norm_zero,mul_zero] at hh; exact (norm_nonneg _).not_gt hh
    exact ((h.parts t z).2.div (h.parts t z).1 hn).differentiableWithinAt
  intro t ht
  have ha := slice_smooth h.smooth t
  refine ⟨((ha.continuous_conjWirtingerDeriv_apply 1).measurable.div
    (first_continuous ha).measurable).aestronglyMeasurable,.of_forall (hbound _ ht),
    .of_forall fun z hz => ?_⟩
  simp [dilatation,hf z (mt (@hr z) hz) t]

/-- Holomorphic dependence of the normalized chart at every fixed
exterior point. Only the critical germs need holomorphic models.
There is no uniform size requirement on their neighborhoods. -/
theorem finite_motion {Z : ℂ → ℂ ≃ₜ ℂ}
    (hb : IsCompact B) (hf : ContDiff ℝ 1 (F c)) (hk : k < 1)
    (hd : ∀ z, ‖second (F c) z‖ ≤ (k:ℝ) * ‖first (F c) z‖)
    (ho : ∀ z ∈ Bᶜ, second (F c) z = 0)
    (hi : ∀ z ∈ B, first (F c) z ≠ 0 → InvertibleNear F c z)
    (hg : ∀ p, AnalyticAt ℂ (uncurry G) p)
    (hc : ∀ z ∈ B, first (F c) z = 0 →
      z ∈ interior B ∧ uncurry F =ᶠ[𝓝 (c,z)] uncurry G)
    (hn : ∃ a ∈ Bᶜ, ∃ b ∈ Bᶜ, F c a ≠ F c b)
    (hs : ∀ᶠ t in 𝓝 c, EqOn (F t) (F c) Bᶜ ∧ Resolved (F t) (Z t))
    (hx : x ∈ Bᶜ) : DifferentiableAt ℂ (fun t => Z t x) c := by
  obtain ⟨A,h⟩ := modification hb hf hg hc
  obtain ⟨R,hR⟩ := hb.isBounded.subset_closedBall 0
  obtain ⟨U,k',hu,hh,he⟩ := h.coefficients hb hR hk hd ho
  obtain ⟨p,_,_,hp,_,_,_,_,hr⟩ := measurable_riemann_mapping hh.small
  choose! M u v hm _ using fun t ht => hr (hh.data t ht)
  have ha := (hh.motion (A:=fun t => M t) (fun t ht => ⟨_,_,_,hp.le,hm _ ht⟩)
    x).differentiableAt (hh.domain.mem_nhds hu)
  apply ha.congr_of_eventuallyEq
  have hl := finite_lift hb h.start.symm
    (fun z hz => or_iff_not_imp_right.mpr fun hh' =>
      (h.critical z hz (not_not.mp (mt (hi z hz) hh'))).1)
    (fun _ _ => .of_forall fun _ => h.smooth.continuous.continuousAt)
    (hs.mono fun t ht => ht.1.trans (h.fixed t).symm)
  obtain ⟨a,ha',b,hb',hn⟩ := hn
  filter_upwards [hl,hs,hh.domain.mem_nhds hu] with t hl ht htu
  obtain ⟨l,hc',ho',he'⟩ := hl
  have hL : l =ᶠ[cobounded ℂ] id :=
    ho'.eventuallyEq_of_mem (by rw [cobounded_eq_cocompact]; exact hb.compl_mem_cocompact)
  have hM := resolved_of_solution (H:=M t) (slice_smooth h.smooth t)
    (he t htu) (hm t htu) hp.le hh.small (hh.data t htu)
  have hl' := ht.2.compare hM hc' he' hL
    ⟨a,b,by rw [h.fixed t ha',h.fixed t hb']; exact hn⟩
  exact (congrArg (Z t) (ho' hx).symm).trans (congrFun hl' x)

end Variation

end LeanLibrary.Tuning
