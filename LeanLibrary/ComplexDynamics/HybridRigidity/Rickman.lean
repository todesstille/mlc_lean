module

public import LeanLibrary.ComplexDynamics.HybridRigidity.ZeroTrace

/-! A holomorphic version of the Rickman gluing step of Douady–Hubbard,
Proposition 6. Only the local Sobolev hypotheses on the original map
and injectivity of the replacement off the compact set are used. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity
open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal RealInnerProductSpace

variable {V W U : Opens ℂ} {f : ℂ → ℂ} {D : ℂ → ℂ →L[ℝ] ℂ}

theorem extend_complex (hb : Bornology.IsBounded (U : Set ℂ))
    (hc : ContinuousOn f (closure (U : Set ℂ))) (hz : ∀ x ∈ V, x ∉ U → f x = 0)
    (hd : MemLp D 2 (volume.restrict U)) (hw : HasWeakFDerivOn volume U f D)
    {ψ : ℂ → ℝ} (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hp : tsupport ψ ⊆ V)
    (hwv : W ≤ V) (he : ∀ x ∈ W, ψ =ᶠ[𝓝 x] fun _ => 1) :
    HasWeakFDerivOn volume W f ((U : Set ℂ).indicator D) := by
  have hk := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
  have hu : MemLp f 2 (volume.restrict U) := by
    refine (memLp_two_iff_integrable_sq_norm
      ((hc.mono subset_closure).aestronglyMeasurable U.isOpen.measurableSet)).mpr ?_
    exact ((hc.norm.pow 2).integrableOn_compact hk).mono_set subset_closure
  have part (L : ℂ →L[ℝ] ℝ) :
      HasWeakFDerivOn volume W (fun x => L (f x))
        ((U : Set ℂ).indicator fun x => L.comp (D x)) :=
    extend_scalar hb (L.continuous.comp_continuousOn hc)
      (fun x hx hn => by rw [hz x hx hn,map_zero]) (hu.continuousLinearMap_comp L)
      (hd.continuousLinearMap_comp (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ L))
      (hw.clm_comp L) hs hp hwv he
  have h := ((part reCLM).clm_comp ofRealCLM).add
    (((part imCLM).clm_comp ofRealCLM).const_smul I)
  have heq (z : ℂ) : (z.re:ℂ) + I * z.im = z := by rw [mul_comm,Complex.re_add_im]
  refine (h.congr_ae (w := f) (.of_forall fun x => heq _)).congr_ae_deriv
    (.of_forall fun x => ?_)
  ext z
  by_cases hx : x ∈ U
  · simp only [Pi.add_apply,Pi.smul_apply,indicator_of_mem hx,add_apply,
      ContinuousLinearMap.comp_apply,smul_apply]
    exact heq _
  · simp [hx]

theorem external_L2 (hc : Continuous f) (hb : Bornology.IsBounded (U : Set ℂ))
    (hd : ∀ z ∈ U, DifferentiableAt ℂ f z) (hi : InjOn f U) :
    MemLp (fderiv ℝ f) 2 (volume.restrict U) := by
  have hk := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩
  have h := integrableOn_norm_deriv_sq_of_isBounded hd U.isOpen.measurableSet.nullMeasurableSet
    hi ((hk.image hc).isBounded.subset (image_mono subset_closure))
  apply (memLp_two_iff_integrable_sq_norm (measurable_fderiv ℝ f).aestronglyMeasurable).mpr
  apply Integrable.congr h
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
  rw [((hd z hz).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.norm_restrictScalars,ContinuousLinearMap.norm_toSpanSingleton]

/-- Holomorphic replacement off a compact set. There is no assumption
on boundary measure or on accessibility of its points. -/
theorem rickman {K : Set ℂ} {H G : ℂ → ℂ} (hk : IsCompact K) (hi : K ⊆ V)
    (hc : ContinuousOn H V) (hw : HasWeakFDerivOn volume V H D)
    (hd : MemLp D 2 (volume.restrict V))
    (hcr : ∀ᵐ z ∂volume.restrict K, D z 1 + I * D z I = 0)
    (hg : Continuous G) (he : EqOn G H K) (ha : AnalyticOnNhd ℂ G Kᶜ)
    (hj : InjOn G Kᶜ) : Differentiable ℂ G := by
  obtain ⟨ψ,_,_,h1,hk',hp⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one V.isOpen hi
  let B : Opens ℂ := ⟨interior (tsupport ψ),isOpen_interior⟩
  let U : Opens ℂ := ⟨(B : Set ℂ) ∩ Kᶜ, B.isOpen.inter hk.isClosed.isOpen_compl⟩
  have hkb : K ⊆ B := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h1 x hx] with y hy
    exact subset_tsupport _ (show y ∈ support ψ from by simp [mem_support,hy])
  obtain ⟨χ,hs,_,hχ,_,hχs⟩ := hk.exists_contDiff_cutoff_eventuallyEq_one B.isOpen hkb
  let W : Opens ℂ := ⟨interior {x | χ x = 1} ∩ (B : Set ℂ),isOpen_interior.inter B.isOpen⟩
  have hb : (B : Set ℂ) ⊆ tsupport ψ := interior_subset
  have hu : (U : Set ℂ) ⊆ tsupport ψ := fun x hx => hb hx.1
  have huv : U ≤ V := hu.trans hp
  have hwv : W ≤ V := fun x hx => hp (hb hx.2)
  have hkw : K ⊆ W := fun x hx => ⟨mem_interior_iff_mem_nhds.mpr (hχ x hx),hkb hx⟩
  have hψ (x : ℂ) (hx : x ∈ W) : χ =ᶠ[𝓝 x] fun _ => 1 :=
    mem_interior_iff_mem_nhds.mp hx.1
  have hcl : closure (U : Set ℂ) ⊆ V := (closure_minimal hu (isClosed_tsupport _)).trans hp
  have hb' : Bornology.IsBounded (U : Set ℂ) := hk'.isBounded.subset hu
  have hA (z : ℂ) (hz : z ∈ U) := (ha z hz.2).differentiableAt
  have hL := external_L2 hg hb' hA (hj.mono (show (U : Set ℂ) ⊆ Kᶜ from inter_subset_right))
  have : IsFiniteMeasure (volume.restrict (U : Set ℂ)) := (isFiniteMeasure_restrict (μ := volume) (s := (U : Set ℂ))).mpr hb'.measure_lt_top.ne
  have hdG : HasWeakFDerivOn volume U G (fderiv ℝ G) :=
    hasWeakFDerivOn_of_differentiableOn (IntegrableOn.locallyIntegrableOn
      (hL.integrable (by norm_num))) (fun z hz => (hA z hz).restrictScalars ℝ)
  have hz (x : ℂ) (hx : x ∈ B) (hn : x ∉ U) : (G-H) x = 0 := by
    have hm : x ∈ K := by_contra fun h => hn ⟨hx,h⟩
    exact sub_eq_zero.mpr (he hm)
  have hδ := extend_complex (V := B) hb' (hg.continuousOn.sub (hc.mono hcl)) hz
    (hL.sub (hd.mono_measure (Measure.restrict_mono huv le_rfl))) (hdG.sub (hw.mono huv))
    hs hχs (show W ≤ B from fun x hx => hx.2) hψ
  have hsum := (hδ.add (hw.mono hwv)).congr_ae (w := G) (.of_forall (fun x => sub_add_cancel _ _))
  have hbar : HasWeakConjWirtingerDerivOn volume W G 0 := by
    refine hsum.hasWeakConjWirtingerDerivOn.congr_ae_deriv ?_
    rw [Filter.EventuallyEq,ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [(ae_restrict_iff' hk.isClosed.measurableSet).mp hcr] with z hz hw'
    by_cases h : z ∈ K
    · have hnot : z ∉ U := fun h' => h'.2 h
      simp only [Pi.add_apply,indicator_of_notMem hnot,zero_add,smul_eq_mul,hz h,mul_zero,
        Pi.zero_apply]
    · have hm : z ∈ U := ⟨hw'.2,h⟩
      simp only [Pi.add_apply,indicator_of_mem hm,Pi.sub_apply,sub_add_cancel,smul_eq_mul,
        ((hA z hm).hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv,
        Pi.zero_apply]
      change (2:ℂ)⁻¹ * (1 * deriv G z + I * (I * deriv G z)) = 0
      rw [one_mul,← mul_assoc,I_mul_I,neg_one_mul,add_neg_cancel,mul_zero]
  intro z
  by_cases h : z ∈ K
  · exact (hbar.differentiableOn hg.continuousOn).differentiableAt (W.isOpen.mem_nhds (hkw h))
  · exact (ha z h).differentiableAt

end LeanLibrary.HybridRigidity
