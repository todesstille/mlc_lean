module

public import LeanLibrary.ComplexDynamics.Tuning.Orientation

/-! Uniform local factorization of charts after arbitrary affine changes of scale. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.Tuning

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology


open Bornology LeanLibrary.Beltrami LeanLibrary.HybridRigidity LeanLibrary.Surgery
open scoped ComplexConjugate Polynomial

variable {f g l μ u v : ℂ → ℂ} {H G : ℂ ≃ₜ ℂ} {x y z a b : ℂ} {r s R C : ℝ}
  {p q : ℝ≥0∞} {k : ℝ≥0} {U V K : Set ℂ}

def zoom (x a : ℂ) (z : ℂ) := x + a*z

theorem zoom_injective (x : ℂ) (ha : a ≠ 0) : Injective (zoom x a) :=
  fun _ _ h => mul_left_cancel₀ ha (add_left_cancel h)

theorem direct_zoom (h : PlaneQC H) (x : ℂ) (ha : a ≠ 0) (z : ℂ) :
    DirectAt (H ∘ zoom x a) {z} z := by
  obtain ⟨U,l,hu,hs,hc,he⟩ := h.direct {zoom x a z} _ rfl
  have ht : Continuous (zoom x a) := by unfold zoom; fun_prop
  have hm : MapsTo (zoom x a) (zoom x a ⁻¹' U ∩ ({z} : Set ℂ)ᶜ)
      (U ∩ ({zoom x a z} : Set ℂ)ᶜ) :=
    fun w hw => ⟨hw.1,fun e => hw.2 (zoom_injective x ha e)⟩
  refine ⟨_,fun w => l (zoom x a w) + Complex.log a,hu.preimage ht,
    singleton_subset_iff.mpr (hs rfl),(hc.comp ht.continuousOn hm).add continuousOn_const,?_⟩
  intro w hw
  rw [Complex.exp_add,he _ (hm hw),Complex.exp_log ha,
    show zoom x a w - zoom x a z = a*(w-z) by unfold zoom; ring]
  simp only [comp_apply]
  field_simp

theorem measurable_coeffs (f : ℂ → ℂ) : Measurable (first f) ∧ Measurable (second f) := by
  have hm (w : ℂ) : Measurable (fun z => fderiv ℝ f z w) :=
    (show Continuous (fun A : ℂ →L[ℝ] ℂ => A w) by fun_prop).measurable.comp
      (measurable_fderiv ℝ f)
  unfold first second
  simp only [wirtingerDeriv_apply,conjWirtingerDeriv_apply]
  constructor <;> fun_prop

def clippedOn (f : ℂ → ℂ) (R : ℝ) : ℂ → ℂ :=
  (ball (0:ℂ) R).indicator (second f / first f)

theorem clippedOn_measurable (f : ℂ → ℂ) (R : ℝ) : Measurable (clippedOn f R) :=
  ((measurable_coeffs f).2.div (measurable_coeffs f).1).indicator measurableSet_ball

theorem clipped_region {T : Opens ℂ} (ht : (T : Set ℂ) ⊆ ball 0 R)
    (h : Surgery.Controlled C (T : Set ℂ) f)
    (hb : ∀ z, HasFDerivAt f (fderiv ℝ f z) z →
      ‖fderiv ℝ f z‖^2 ≤ C * |(fderiv ℝ f z).det| →
      ‖second f z‖ ≤ (k:ℝ) * ‖first f z‖) :
    Data ((T : Set ℂ).indicator (second f / first f)) k R ∧
    ∀ x ∈ (T : Set ℂ), EnergyAt f
      (fun z => wirtingerPartsCLM (first f z) ((T : Set ℂ).indicator (second f / first f) z * first f z)) x := by
  obtain ⟨V,A,hs,_,_,hw,hm,_,hd⟩ := h
  have hi : T ≤ V := hs
  have hder : ∀ᵐ z ∂volume.restrict (T : Set ℂ),
      fderiv ℝ f z = A z ∧ ‖second f z‖ ≤ (k:ℝ) * ‖first f z‖ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hi hd] with z hz
    refine ⟨hz.1.fderiv,?_⟩
    exact hb z hz.1.differentiableAt.hasFDerivAt (by rw [hz.1.fderiv]; exact hz.2)
  constructor
  · have hm' := (((measurable_coeffs f).2.div (measurable_coeffs f).1).indicator T.isOpen.measurableSet)
    refine ⟨hm'.aestronglyMeasurable,?_,.of_forall fun z hz =>
      indicator_of_notMem (mt (fun h => ball_subset_closedBall (ht h)) hz) _⟩
    filter_upwards [(ae_restrict_iff' T.isOpen.measurableSet).mp hder] with z hz
    by_cases h : z ∈ (T : Set ℂ)
    · rw [indicator_of_mem h,Pi.div_apply,norm_div]
      by_cases h' : first f z = 0
      · simp [h']
      exact (div_le_iff₀ (norm_pos_iff.mpr h')).mpr (hz h).2
    · simp [h]
  · intro x hx
    have hh : A =ᵐ[volume.restrict (T : Set ℂ)]
        (fun z => wirtingerPartsCLM (first f z) ((T : Set ℂ).indicator (second f / first f) z * first f z)) := by
      filter_upwards [hder,ae_restrict_mem T.isOpen.measurableSet] with z hz hz'
      have h' : (T : Set ℂ).indicator (second f / first f) z * first f z = second f z := by
        rw [indicator_of_mem (show z ∈ (T : Set ℂ) from hz'),Pi.div_apply]
        by_cases han : first f z = 0
        · have hb := hz.2
          simp [han] at hb
          simp [hb]
        exact div_mul_cancel₀ _ han
      rw [← hz.1,h',fderiv_eq_wirtingerPartsCLM]
      rfl
    exact ⟨T,hx,isBounded_ball.subset ht,(hw.mono hi).congr_ae_deriv hh,
      (hm.mono_measure (Measure.restrict_mono hi le_rfl)).ae_eq hh⟩

theorem clippedOn_data
    (h : Surgery.Controlled C (ball 0 R) f)
    (hb : ∀ z, HasFDerivAt f (fderiv ℝ f z) z →
      ‖fderiv ℝ f z‖^2 ≤ C * |(fderiv ℝ f z).det| →
      ‖second f z‖ ≤ (k:ℝ) * ‖first f z‖) :
    Data (clippedOn f R) k R ∧
    ∀ x ∈ ball (0:ℂ) R, EnergyAt f
      (fun z => wirtingerPartsCLM (first f z) (clippedOn f R z * first f z)) x :=
  clipped_region (T:=⟨ball 0 R,isOpen_ball⟩) (R:=R) (Subset.refl _) h hb

def clipped (f : ℂ → ℂ) : ℂ → ℂ :=
  (ball (0:ℂ) 1).indicator (second f / first f)

theorem clipped_measurable (f : ℂ → ℂ) : Measurable (clipped f) :=
  ((measurable_coeffs f).2.div (measurable_coeffs f).1).indicator measurableSet_ball

theorem clipped_data (hc : Continuous f) (ho : ∀ z, DirectAt f {z} z)
    (h : Surgery.Controlled C (ball 0 1) f) (hC : 1 ≤ C) (he : (k : ℝ) = 1-(2*C)⁻¹) :
    Data (clipped f) k 1 ∧
    ∀ x ∈ ball (0:ℂ) 1, EnergyAt f
      (fun z => wirtingerPartsCLM (first f z) (clipped f z * first f z)) x := by
  refine clippedOn_data h (fun z hz hs => ?_)
  rw [he]
  exact local_dilatation hc (ho z) hz hC hs

/-- The factor on the unit disk may be chosen from one family of
principal charts. Its coefficient bound depends only on the original
distortion, independently of the center and complex scale. -/
theorem factor_uniform (hC : 1 ≤ C) :
    ∃ k : ℝ≥0, k < 1 ∧ ∀ {H : ℂ ≃ₜ ℂ}, PlaneQC H →
      (∀ K : Set ℂ, IsBounded K → Surgery.Controlled C K H) → ∀ x a : ℂ, a ≠ 0 →
      ∃ (G : ℂ ≃ₜ ℂ) (μ : ℂ → ℂ) (p : ℝ≥0∞) (u v : ℂ → ℂ), Data μ k 1 ∧ 2 ≤ p ∧ Solution μ p G u v ∧
        DifferentiableOn ℂ ((H ∘ zoom x a) ∘ G.symm) (G '' ball (0:ℂ) 1) := by
  have ht : 1 ≤ 2*C := by linarith
  let k : ℝ≥0 := ⟨1-(2*C)⁻¹,sub_nonneg.mpr (inv_le_one_of_one_le₀ ht)⟩
  have hk : k < 1 := by
    change 1-(2*C)⁻¹ < (1:ℝ)
    exact sub_lt_self _ (inv_pos.mpr (by linarith))
  refine ⟨k,hk,fun {H} h hb x a ha => ?_⟩
  let F := H ∘ zoom x a
  have hf : Continuous F := H.continuous.comp (by unfold zoom; fun_prop)
  have he : Surgery.Controlled C (ball 0 1) F := by
    apply conformal_pre hb _ _ (zoom_injective x ha) _ isBounded_ball
    · unfold zoom; fun_prop
    · unfold zoom; fun_prop
    · intro z; unfold zoom; simpa [deriv_const_add,deriv_const_mul] using ha
  obtain ⟨d,hE⟩ := clipped_data (k:=k) hf (direct_zoom h x ha) he hC rfl
  obtain ⟨p,_,_,hp,_,_,_,_,hs⟩ := measurable_riemann_mapping hk
  obtain ⟨G,u,v,hG,_⟩ := hs d
  refine ⟨G,_,p,u,v,d,hp.le,hG,?_⟩
  have hm := measurable_parts (measurable_coeffs F).1
    ((clipped_measurable F).mul (measurable_coeffs F).1)
  rintro _ ⟨z,hz,rfl⟩
  exact (factor hG hp.le hk d hf hm (hE _ (by rwa [G.symm_apply_apply]))
    (.of_forall fun w => ⟨first F w,rfl⟩)).differentiableWithinAt

theorem local_factor (h : PlaneQC H) :
    ∃ k : ℝ≥0, k < 1 ∧ ∀ x a : ℂ, a ≠ 0 →
      ∃ (G : ℂ ≃ₜ ℂ) (μ : ℂ → ℂ) (p : ℝ≥0∞) (u v : ℂ → ℂ), Data μ k 1 ∧ 2 ≤ p ∧ Solution μ p G u v ∧
        DifferentiableOn ℂ ((H ∘ zoom x a) ∘ G.symm) (G '' ball (0:ℂ) 1) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  obtain ⟨_,hk,hf⟩ := factor_uniform hC
  exact ⟨_,hk,hf h (fun K hK => (hb K hK).1)⟩

end LeanLibrary.Tuning
