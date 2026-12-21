module

public import LeanLibrary.ComplexDynamics.MultiplierRegularity.Defs

public section

namespace LeanLibrary.MultiplierRegularity

open Complex Function Filter Metric Set MeasureTheory
open scoped Topology Pointwise
open LeanLibrary.QuadraticContact

theorem mass_reflection {H : ℂ → ℂ} {A T : Set ℂ} (ha : MeasurableSet A)
    (hu : A ∪ -A = T) (hi : A ∩ -A ⊆ {0})
    (hint : IntegrableOn (fun w => ‖H w‖) T) :
    (∫ w in A, ‖H w‖ + ‖H (-w)‖) = mass H T := by
  -- BEGIN PROOF
  let f : ℂ → ℝ := fun w ↦ ‖H w‖
  have hA : IntegrableOn f A := hint.mono_set (hu ▸ subset_union_left)
  have hnegA : IntegrableOn f (-A) := hint.mono_set (hu ▸ subset_union_right)
  have hfneg : IntegrableOn (fun w ↦ f (-w)) A := by
    simpa only [neg_neg] using hnegA.comp_neg
  have hreflect : (∫ w in A, f (-w)) = ∫ w in -A, f w := by
    rw [← integral_indicator ha, ← integral_indicator ha.neg,
      ← integral_neg_eq_self ((-A).indicator f) volume]
    refine integral_congr_ae (Eventually.of_forall (fun w ↦ ?_))
    change A.indicator (fun x ↦ f (-x)) w = (-A).indicator f (-w)
    by_cases hw : w ∈ A
    · rw [indicator_of_mem hw, indicator_of_mem (Set.neg_mem_neg.mpr hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem (fun h ↦ hw (Set.neg_mem_neg.mp h))]
  have hdisjoint : AEDisjoint volume A (-A) :=
    measure_mono_null hi (by simp)
  change (∫ w in A, f w + f (-w)) = ∫ w in T, f w
  rw [integral_add hA hfneg, hreflect, ← setIntegral_union₀ hdisjoint ha.neg.nullMeasurableSet
    hA hnegA, hu]
  -- END PROOF

end LeanLibrary.MultiplierRegularity
