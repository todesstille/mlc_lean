module

public import LeanLibrary.ComplexDynamics.PeriodIntegrals.Sheets

/-! PeriodIntegrals — Combine. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PeriodIntegrals

open Complex Function Set Filter Metric Topology MeasureTheory
open scoped ENNReal
open LeanLibrary.PeriodExtension
variable {M L z w : ℂ} {F : ℂ → ℂ} {k j : ℤ × ℤ} {s : Set ℂ}
variable {ι : Type*} {D : ι → Set ℂ}

open LeanLibrary.PeriodTiles
variable {A : ℂ ≃ₜ ℂ} {B : ℂ → ℂ}

/-- Almost everywhere the density vanishes away from the visits,
allowing representatives in all translates of the tile. -/
def Supported (M : ℂ) (D : ι → Set ℂ) (B : ℂ → ℂ) :=
  ∀ᵐ z : ℂ, z ∈ tile M → B z ≠ 0 → ∃ i k, z + shift M k ∈ D i

theorem integral_sum [Countable ι] (h : Separate M D) (hM : 0 < M.re)
    (hp : Repeats M B) (ht : IntegrableOn B (tile M))
    (hs : ∀ i, MeasurableSet (D i)) (hb : ∀ i, IntegrableOn B (D i))
    (hu : Supported M D B) :
    HasSum (fun i => ∫ z in D i, B z) (∫ z in tile M, B z) := by
  have hh : (⋃ i, sheet M (D i)) ⊆ tile M :=
    iUnion_subset fun _ _ hz => (mem_sheet.mp hz).1
  have hz : ∀ᵐ z : ℂ, z ∈ tile M \ ⋃ i, sheet M (D i) → B z = 0 := by
    filter_upwards [hu] with z hz h'
    by_contra hn
    obtain ⟨i,k,hk⟩ := hz h'.1 hn
    exact h'.2 (mem_iUnion.mpr ⟨i,mem_sheet.mpr ⟨h'.1,k,hk⟩⟩)
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurable_tile M).nullMeasurableSet hh hz]
  have he := hasSum_integral_iUnion (fun i => measurable_sheet (hs i) M)
    (disjoint_sheet h) (ht.mono_set hh)
  simpa only [fun i => integrate_sheet h hM hp ht (hs i) (hb i)] using he

theorem sum_cost {u v : ι → ℝ} {a b C : ℝ} {T : ι → ℂ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu' : Summable u ∧ ∑' i, u i ≤ a) (hv' : Summable v ∧ ∑' i, v i ≤ b)
    (hC : 0 ≤ C) (ht : HasSum T z) (he : ∀ i, ‖T i‖ ≤ C * √(u i*v i)) :
    ‖z‖ ≤ C * √(a*b) := by
  have ha := (tsum_nonneg hu).trans hu'.2
  rw [Real.sqrt_mul ha]
  refine le_of_tendsto ht.norm (Eventually.of_forall fun s => ?_)
  calc
    ‖∑ i ∈ s, T i‖ ≤ ∑ i ∈ s, ‖T i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, C * (√(u i)*√(v i)) := Finset.sum_le_sum fun i _ =>
      by rw [← Real.sqrt_mul (hu i)]; exact he i
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Real.sum_sqrt_mul_sqrt_le s hu hv).trans
        (mul_le_mul (Real.sqrt_le_sqrt ((hu'.1.sum_le_tsum _ (fun i _ => hu i)).trans hu'.2))
          (Real.sqrt_le_sqrt ((hv'.1.sum_le_tsum _ (fun i _ => hv i)).trans hv'.2))
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hC

end LeanLibrary.PeriodIntegrals
