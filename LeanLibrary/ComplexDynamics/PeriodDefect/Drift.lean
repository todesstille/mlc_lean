module

public import LeanLibrary.ComplexDynamics.TileMeans.Result

/-! Part I §7. Exact integral of the weak antiholomorphic derivative on the torus. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodDefect

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

open LeanLibrary.PeriodIntegrals

open TopologicalSpace TauCeti
variable {u : ℂ → ℝ} {a : ℂ}

open LeanLibrary.TileMeans
variable {E : ℂ → ℂ →L[ℝ] ℂ}

theorem shifted_local (hb : LocallyIntegrable B) (a : ℂ) :
    LocallyIntegrable (fun z => B (a+z)) := by
  apply locallyIntegrable_iff.mpr
  intro K hk
  let T (z : ℂ) := z + a
  have he : T ⁻¹' (T '' K) = K :=
    preimage_image_eq _ (show Injective T from fun _ _ h => add_right_cancel h)
  have hc : Continuous T := continuous_id.add continuous_const
  have ht := ((measurePreserving_add_right volume a).integrableOn_comp_preimage
    (MeasurableEquiv.addRight _).measurableEmbedding).mpr (hb.integrableOn_isCompact (hk.image hc))
  rw [show (fun z => z+a) ⁻¹' (T '' K) = K from he] at ht
  simp_rw [add_comm a]
  exact ht

theorem derivative_repeats (hf : ∀ k z, F (z+shift M k) = F z)
    (h : HasWeakLineDerivOn volume ⊤ F B a) : Repeats M B := by
  intro k
  let t := shift M k
  obtain ⟨_,hg,hb,_⟩ := hasWeakLineDerivOn_iff_testFunction.mp h
  have hh : HasWeakLineDerivOn volume ⊤ F (fun z => B (z+t)) a := by
    refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,hg,?_,fun φ => ?_⟩
    · simp_rw [add_comm _ t]
      exact locallyIntegrableOn_univ.mpr (shifted_local (locallyIntegrableOn_univ.mp hb) _)
    · have he := shifted_test h φ t
      simp_rw [add_comm t] at he
      simp only [t,hf] at he
      exact he
  simpa only [Opens.coe_top,Measure.restrict_univ] using! hh.ae_eq h

/-- Linear part with the right translational defect. -/
def linear (M L : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.id ℝ ℂ + Complex.reCLM.smulRight ((L-M)/(M.re:ℂ))

theorem linear_apply (M L z : ℂ) :
    linear M L z = z + (z.re:ℂ) * ((L-M)/(M.re:ℂ)) := by
  simp [linear,Complex.real_smul]

theorem linear_shift (hM : 0 < M.re) (L : ℂ) (k : ℤ × ℤ) :
    linear M L (shift M k) = shift L k := by
  rw [linear_apply,shift_re,shift,shift]
  push_cast
  have hn : (M.re:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

theorem defect_periodic (hM : 0 < M.re) (h : Deck F M L) (k : ℤ × ℤ) (z : ℂ) :
    (F - ⇑(linear M L)) (z + shift M k) = (F - ⇑(linear M L)) z := by
  rw [Pi.sub_apply,deck_shift h,map_add,linear_shift hM,add_sub_add_right_eq_sub]
  rfl

end LeanLibrary.PeriodDefect
