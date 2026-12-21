module

public import LeanLibrary.ComplexDynamics.SheetVariation.Arc

/-! SheetVariation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SheetVariation








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

open LeanLibrary.WindowSlices
variable {F H : ℂ → ℂ} {M : ℝ}

open LeanLibrary.WindowOscillation

open LeanLibrary.LiftSmoothing
variable {D : ℂ → ℂ} {E : ℂ → ℂ →L[ℝ] ℂ}

/-- L¹ estimate for a homeomorphism on a holomorphic image. The
derivative floor is measured in the conformal parameter, and no
quantitative dilatation bound occurs. -/
theorem oscillation {A : ℂ ≃ₜ ℂ} {T : ℝ} (hd : AnalyticOnNhd ℂ D (window a b c d))
    (hi : InjOn D (window a b c d)) (h : HasWeakFDerivOn volume ⊤ (⇑A) E)
    (hT : 0 < T) (ht : ∀ z ∈ window a b c d, T ≤ ‖deriv D z‖)
    (hδ : 0 < δ) (hz : z ∈ inner a b c d δ) (hw : w ∈ inner a b c d δ) :
    dist (A (D z)) (A (D w)) * T ≤
      (4*δ⁻¹)*(∫ z in D '' window a b c d, density E z) := by
  have hk := compact a b c d
  obtain ⟨f,hf,hu,he⟩ := LiftSmoothing.approximate h A.continuous
    (hk.image_of_continuousOn hd.continuousOn)
  have ho : ∀ x ∈ window a b c d, OpenAt (A ∘ D) x := by
    intro x hx U hU
    have hh := (hd _ hx).hasStrictDerivAt.map_nhds_eq
      (norm_pos_iff.mp (hT.trans_le (ht _ hx)))
    rw [image_comp]
    apply A.isOpenMap.image_mem_nhds
    rw [← hh]
    exact image_mem_map hU
  have hv := (hu.comp D).mono (show window a b c d ⊆ D ⁻¹' (D '' window a b c d) from
    subset_preimage_image ..)
  have hc := (he.div_const T).congr (fun n => (image_cost hd hk hi (f n) T).symm)
  have hl := WindowOscillation.limit (A.continuous.comp_continuousOn hd.continuousOn) ho
    (fun n => control hd (hf n) hT ht) hv hc hδ hz hw
  refine (mul_le_mul_of_nonneg_right hl hT.le).trans_eq ?_
  field_simp

end LeanLibrary.SheetVariation
