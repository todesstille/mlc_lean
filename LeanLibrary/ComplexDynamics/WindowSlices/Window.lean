module

public import LeanLibrary.ComplexDynamics.LiftSmoothing.Result

/-! Choose four controlled slices of a planar window by averaging. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowSlices








open Complex Function Set Filter Metric MeasureTheory TauCeti Green Topology
variable {a b c d l r u v x y δ : ℝ} {g : ℂ → ℝ} {z w : ℂ}

def window (a b c d : ℝ) : Set ℂ := verticalRegion a b (fun _ => c) (fun _ => d)

theorem compact (a b c d : ℝ) : IsCompact (window a b c d) :=
  isCompact_verticalRegion continuousOn_const continuousOn_const

theorem mem : z ∈ window a b c d ↔ z.re ∈ Icc a b ∧ z.im ∈ Icc c d := by
  exact mem_verticalRegion

theorem on_product (hc : ContinuousOn g (window a b c d)) :
    Integrable (uncurry fun x y : ℝ => g ⟨x,y⟩)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  rw [Measure.prod_restrict]
  have hh : Continuous (fun t : ℝ × ℝ => (⟨t.1,t.2⟩:ℂ)) := by
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  exact (hc.comp hh.continuousOn (fun _ ht => mem.mpr ht)).integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)

theorem horizontal (hc : ContinuousOn g (window a b c d)) :
    (∫ z in window a b c d, g z) = ∫ y in Icc c d, ∫ x in Icc a b, g ⟨x,y⟩ := by
  exact (integral_verticalRegion continuousOn_const continuousOn_const
    (hc.integrableOn_compact (compact ..))).trans (integral_integral_swap (on_product hc))

theorem pick {f : ℝ → ℝ} (hi : IntegrableOn f (Icc a b)) (hn : ∀ t, 0 ≤ f t)
    (hδ : 0 < δ) (hw : r-l = δ) (ha : a ≤ l) (hb : r ≤ b) :
    ∃ x ∈ Icc l r, f x ≤ δ⁻¹*(∫ u in Icc a b, f u) := by
  have hs : Icc l r ⊆ Icc a b := Icc_subset_Icc ha hb
  have hm : volume (Icc l r) ≠ 0 := by rw [Real.volume_Icc,hw];positivity
  obtain ⟨x,hx,he⟩ := exists_le_setAverage hm (measure_Icc_lt_top.ne) (hi.mono_set hs)
  rw [setAverage_eq,Real.volume_real_Icc,hw,max_eq_left hδ.le,smul_eq_mul] at he
  exact ⟨x,hx,he.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall (fun _ hx => hs hx)))
      (by positivity))⟩

end LeanLibrary.WindowSlices
