module

public import TauCeti.Analysis.Complex.Wirtinger.Weyl
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
public import TauCeti.Analysis.Sobolev.W1p.Extension
public import TauCeti.Analysis.Complex.Conformal.Area

/-! A Sobolev gluing lemma on arbitrary compact sets. Use a cutoff only
at the outer boundary and zero extension across the common zero trace. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.HybridRigidity

open Complex Function Set Filter Metric Topology MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal RealInnerProductSpace

variable {V W U : Opens ℂ}

/-- Extend through the part of the boundary on which f vanishes. The
test cutoff is allowed to be nonzero on this part of the boundary. -/
theorem extend_scalar {f : ℂ → ℝ} {D : ℂ → ℂ →L[ℝ] ℝ}
    (hb : Bornology.IsBounded (U : Set ℂ))
    (hc : ContinuousOn f (closure (U : Set ℂ))) (hz : ∀ x ∈ V, x ∉ U → f x = 0)
    (hu : MemLp f 2 (volume.restrict U)) (hd : MemLp D 2 (volume.restrict U))
    (hw : HasWeakFDerivOn volume U f D)
    {ψ : ℂ → ℝ} (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ) (hp : tsupport ψ ⊆ V)
    (hwv : W ≤ V) (he : ∀ x ∈ W, ψ =ᶠ[𝓝 x] fun _ => 1) :
    HasWeakFDerivOn volume W f ((U : Set ℂ).indicator D) := by
  obtain ⟨v,hv,hg⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu hd hw
  have hk := (isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hb.closure⟩)
  obtain ⟨a,ha⟩ := hk.exists_bound_of_continuousOn hs.continuous.continuousOn
  obtain ⟨b,hh⟩ := hk.exists_bound_of_continuousOn
    (hs.continuous_gradient (by simp)).continuousOn
  let M := max 0 (max a b)
  have hM : 0 ≤ M := le_max_left _ _
  have hx (x : ℂ) (hx : x ∈ U) : |ψ x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (ha _ (subset_closure hx)).trans (le_max_of_le_right (le_max_left _ _))
  have hy (x : ℂ) (hx : x ∈ U) : ‖gradient ψ x‖ ≤ M :=
    (hh _ (subset_closure hx)).trans (le_max_of_le_right (le_max_right _ _))
  let v' := W1p.contDiffSMul ψ hs hM hx hy v
  have hv' : (W1p.value v' : ℂ → ℝ) =ᵐ[volume.restrict U] fun x => ψ x * f x := by
    filter_upwards [W1p.value_contDiffSMul_ae hs hM hx hy v,hv] with x h h' using
      h.trans (by rw [h'];rfl)
  have hB (x : ℂ) (h : x ∈ frontier (U : Set ℂ)) : ψ x * f x = 0 := by
    by_cases hV : x ∈ V
    · exact mul_eq_zero_of_right _ (hz x hV (by
        rw [frontier,U.isOpen.interior_eq] at h; exact h.2))
    · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport (mt (@hp x) hV)) _
  have h0 := W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp : (2:ℝ≥0∞) ≠ ⊤)
    hb (hs.continuous.continuousOn.mul hc) hB hv'
  have hu' := W1p0.hasWeakFDerivOn_indicator (show U ≤ ⊤ from le_top)
    (⟨v',h0⟩ : W1p0 volume U 2)
  have h₁ := (ae_restrict_iff' U.isOpen.measurableSet).mp hv'
  have h₂ := (ae_restrict_iff' U.isOpen.measurableSet).mp hg
  have h₃ := (ae_restrict_iff' U.isOpen.measurableSet).mp
    (W1p.gradient_contDiffSMul_ae hs hM hx hy v)
  refine ((hu'.mono (show W ≤ ⊤ from le_top)).congr_ae (w := f) ?v).congr_ae_deriv ?d
  case d =>
    rw [Filter.EventuallyEq,ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [h₂,h₃] with x h2 h3 hW
    ext z
    change inner ℝ ((U : Set ℂ).indicator (W1p.gradient v' : ℂ → ℂ) x) z =
      ((U : Set ℂ).indicator D x) z
    by_cases hu : x ∈ U
    · have hψ := he x hW
      have hg0 : gradient ψ x = 0 := hψ.gradient_eq.trans (gradient_const x 1)
      rw [indicator_of_mem hu,indicator_of_mem hu,show W1p.gradient v' x = _ from h3 hu,
        hg0,smul_zero,add_zero,hψ.eq_of_nhds,one_smul,h2 hu,InnerProductSpace.toDual_symm_apply]
    · simp [indicator_of_notMem hu]
  case v =>
    rw [Filter.EventuallyEq,ae_restrict_iff' W.isOpen.measurableSet]
    filter_upwards [h₁] with x h1 hW
    change (U : Set ℂ).indicator (W1p.value v' : ℂ → ℝ) x = f x
    by_cases hu : x ∈ U
    · rw [indicator_of_mem hu,h1 hu,(he x hW).eq_of_nhds,one_mul]
    · rw [indicator_of_notMem hu,hz x (hwv hW) hu]

end LeanLibrary.HybridRigidity
