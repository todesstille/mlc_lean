module

public import LeanLibrary.ComplexDynamics.TileMeans.Moved

/-! TileMeans — Average. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TileMeans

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

theorem shifted (hM : 0 < M.re) (hp : Repeats M B) (a : ℂ)
    (ht : IntegrableOn B (tile M)) (hs : IntegrableOn B (moved M a)) :
    (∫ z in tile M, B (z+a)) = ∫ z in tile M, B z := by
  have he := integrate_sheet (moved_separate hM a) hM hp ht
    (i:=()) (moved_measurable M a) hs
  rw [moved_sheet hM] at he
  have hm := (measurePreserving_add_right volume a).restrict_preimage (moved_measurable M a)
  rw [preimage_moved] at hm
  exact (hm.integral_comp (MeasurableEquiv.addRight _).measurableEmbedding B).trans he.symm

theorem shift_norm (hM : 0 < M.re) (hp : Repeats M B) (hb : LocallyIntegrable B)
    (a : ℂ) : (∫ z in tile M, ‖B (z+a)‖) = ∫ z in tile M, ‖B z‖ := by
  have he : Repeats M (fun z => (‖B z‖:ℂ)) :=
    fun k => (hp k).mono fun _ hz => by simp only [hz]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  exact shifted hM he a (local_on hb (tile_bounded _)).norm.ofReal
    (local_on hb (moved_bounded _ _)).norm.ofReal

theorem shifted_integrable (hb : LocallyIntegrable B) (M a : ℂ) :
    IntegrableOn (fun z => B (z+a)) (tile M) := by
  have hh := ((measurePreserving_add_right volume a).integrableOn_comp_preimage
    (MeasurableEquiv.addRight _).measurableEmbedding).mpr (local_on hb (moved_bounded M a))
  rw [preimage_moved] at hh
  exact hh

/-- Average the translates of an integrable weight against a periodic
density. This avoids any regularity assumption at the edges of a tile. -/
theorem weighted (hM : 0 < M.re) (hp : Repeats M B) (hb : LocallyIntegrable B)
    (hu : Integrable u) :
    (∫ z in tile M, ∫ w, u w • B (z+w)) = (∫ w, u w) • (∫ z in tile M, B z) := by
  have ha : AEStronglyMeasurable (fun p : ℂ × ℂ => u p.1 • B (p.2+p.1))
      (volume.prod (volume.restrict (tile M))) := by
    have hh := hb.aestronglyMeasurable.comp_quasiMeasurePreserving
      ((quasiMeasurePreserving_add (volume.restrict (tile M)) volume).comp
        Measure.measurePreserving_swap.quasiMeasurePreserving)
    exact (hu.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).smul hh
  have hs : Integrable (uncurry fun w z => u w • B (z+w))
      (volume.prod (volume.restrict (tile M))) := by
    apply (integrable_prod_iff ha).mpr
    refine ⟨Eventually.of_forall fun w => Integrable.smul (u w) (shifted_integrable hb M w),?_⟩
    simp only [norm_smul,integral_const_mul,shift_norm hM hp hb]
    exact hu.norm.mul_const _
  rw [← integral_integral_swap hs]
  simp only [integral_smul]
  have hh (w : ℂ) := shifted hM hp w (local_on hb (tile_bounded M)) (local_on hb (moved_bounded M w))
  simp_rw [hh]
  rw [integral_smul_const]

end LeanLibrary.TileMeans
