module

public import LeanLibrary.ComplexDynamics.StandardTraceIntegral.Intervals

/-! StandardTraceIntegral — Density. -/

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

def edge (D : ℂ → ℂ) (s X : ℝ) :=
  ‖deriv (trace D s) X‖^2 + ‖trace D s X - trace D 0 X‖^2

def density (D : ℂ → ℂ) (X : ℝ) :=
  ‖deriv (trace D 0) X‖^2 + edge D (-1) X + edge D 1 X

theorem positive (D : ℂ → ℂ) (X : ℝ) : 0 ≤ density D X := by
  unfold density edge
  positivity

theorem continuous (ha : AnalyticOnNhd ℂ D slit) : ContinuousOn (density D) (Ici 0) := by
  have hh := smooth ha (by norm_num : |(0:ℝ)| ≤ 1)
  have he (s : ℝ) (hs : |s| ≤ 1) : ContinuousOn (edge D s) (Ici 0) := by
    obtain ⟨hl,hr⟩ := smooth ha hs
    exact (hr.norm.pow 2).add ((hl.sub hh.1).norm.pow 2)
  exact ((hh.2.norm.pow 2).add (he _ (by norm_num))).add (he _ (by norm_num))

theorem pointwise (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hx : X ∈ Icc (k:ℝ) (k+1)) :
    density D X ≤ 770*scale D (k+1)^2 := by
  have hv (s : ℝ) (hs : |s| ≤ 1) :=
    pow_le_pow_left₀ (norm_nonneg _) (speed_control ha hi hs hx) 2
  have hg (s : ℝ) (hs : |s| ≤ 1) :=
    pow_le_pow_left₀ (norm_nonneg _) (gap_control ha hi hs hx) 2
  unfold density edge
  linear_combination hv 0 (by norm_num) + hv 1 (by norm_num) + hv (-1) (by norm_num) +
    hg 1 (by norm_num) + hg (-1) (by norm_num)

def amount (D : ℂ → ℂ) := ∫ X in Ici (0:ℝ), density D X

theorem integral (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hb : Bornology.IsBounded (D '' polygon)) :
    IntegrableOn (density D) (Ici 0) ∧ amount D ≤ 770*cost 7 * area (D '' polygon) := by
  obtain ⟨hs,he⟩ := StandardTraceSpeeds.squared ha hi hb
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left (770:ℝ)
  obtain ⟨hg,hh⟩ := unit_sum (continuous ha) (positive D) ht (fun _ _ => pointwise ha hi)
  rw [tsum_mul_left] at hh
  refine ⟨hg,hh.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← hs.sum_add_tsum_nat_add 1,Finset.sum_range_one] at he
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans he

end LeanLibrary.StandardTraceIntegral
