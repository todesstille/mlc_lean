module

public import LeanLibrary.ComplexDynamics.StandardTraceSpeeds.Result

/-! Integrated standard trace energy and uniform upper layer control. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StandardTraceIntegral

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.CanonicalRays LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets
open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
open LeanLibrary.ModelLayers LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion
open LeanLibrary.PeriodTiles LeanLibrary.ModelSquareSum
variable {k m l : ℕ} {s X : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}
variable {x y w : ℂ}

open LeanLibrary.StandardTraceSpeeds

open scoped Function

theorem unit_sum {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hn : ∀ X, 0 ≤ f X)
    (hs : Summable v) (hv : ∀ k : ℕ, ∀ X ∈ Icc (k:ℝ) (k+1), f X ≤ v k) :
    IntegrableOn f (Ici 0) ∧ (∫ X in Ici (0:ℝ), f X) ≤ ∑' k, v k := by
  let J := fun k : ℕ => Ico (k:ℝ) (k+1)
  have he : Ici 0 = ⋃ k, J k := by
    ext x
    rw [mem_Ici,mem_iUnion]
    exact ⟨fun h => ⟨⌊x⌋₊,Nat.floor_le h,Nat.lt_floor_add_one x⟩,
      by rintro ⟨k,hk⟩; exact (Nat.cast_nonneg _).trans hk.1⟩
  have hd : Pairwise (Disjoint on J) := by
    intro i j h
    apply disjoint_left.mpr
    intro x hx hy
    rcases h.lt_or_gt with h|h
    · exact hx.2.not_ge ((show (i:ℝ)+1 ≤ j by exact_mod_cast h).trans hy.1)
    · exact hy.2.not_ge ((show (j:ℝ)+1 ≤ i by exact_mod_cast h).trans hx.1)
  have hi (k : ℕ) : IntegrableOn f (J k) := by
    have hu : Icc (k:ℝ) (k+1) ⊆ Ici 0 := fun _ h => (Nat.cast_nonneg _).trans h.1
    exact ((hf.mono hu).integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hh (k : ℕ) : (∫ X in J k, f X) ≤ v k := by
    have hc : IntegrableOn (fun _ => v k) (J k) :=
      integrableOn_const (measure_Ico_lt_top.ne)
    refine (setIntegral_mono_on (hi k) hc measurableSet_Ico
      (fun X h => hv k X (Ico_subset_Icc_self h))).trans_eq ?_
    simp [J,Real.volume_real_Ico]
  have hg := Summable.of_nonneg_of_le (fun k => setIntegral_nonneg measurableSet_Ico
    (fun X _ => hn X)) hh hs
  rw [he]
  have ht := integrableOn_iUnion_of_summable_integral_norm hi (by
    simp only [Real.norm_of_nonneg (hn _)];exact hg)
  exact ⟨ht,by rw [integral_iUnion (fun _ => measurableSet_Ico) hd ht];exact hg.tsum_le_tsum hh hs⟩

end LeanLibrary.StandardTraceIntegral
