module

public import LeanLibrary.ComplexDynamics.StandardTraceIntegral.Upper

/-! StandardTraceIntegral — Result. -/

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

def full (D : ℂ → ℂ) := amount D + ceiling D ^ 2

theorem upper_bound (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hb : Bornology.IsBounded (D '' polygon)) :
    full D ≤ 33538 * cost 7 * area (D '' polygon) := by
  obtain ⟨hs,he⟩ := StandardTraceSpeeds.squared ha hi hb
  have hh := hs.sum_le_tsum (Finset.range 2) (fun _ _ => sq_nonneg _)
  rw [Finset.sum_range_succ,Finset.sum_range_one] at hh
  unfold full ceiling
  linear_combination (integral ha hi hb).2 + 32768 * (hh.trans he) +
    16384 * sq_nonneg (scale D 0 - scale D 1)

open LeanLibrary.ExternalUniformization LeanLibrary.KoenigsGerms
open LeanLibrary.ExternalSeries LeanLibrary.ExteriorLogarithm
variable {c M a z : ℂ} {U V G : ℂ → ℂ} {p : ℕ}
local notation "𝓕" => Family c p M V G

/-- Uniform in the return period. The cost includes one simultaneous
upper bound on the derivative and all differences on the top region. -/
theorem summed (h : ExteriorChart c G) (hc : c ∈ filled c)
    (hv : Linear ((quadraticMap c)^[p]) z a U V) (hm : Complex.exp M = a)
    (hb : ∀ i : 𝓕, Bornology.IsBounded (domain i)) :
    Summable (fun i : 𝓕 => full (branch i)) ∧
    ∑' i : 𝓕, full (branch i) ≤ 33538 * cost 7 * (2*Real.pi*M.re) := by
  let _ := ExteriorSheets.countable h hc hv hm
  obtain ⟨hs,ht⟩ := (ExteriorSheets.separate h hc hv hm).area_bound
    (PeriodExtension.log_positive hm hv.expands) (fun i => (open_domain h i).measurableSet)
  have he (i : 𝓕) := upper_bound (sheet i).analytic
    ((sheet i).injective (slit_injective h)) (hb i)
  have hr := hs.mul_left (33538*cost 7)
  have hg := Summable.of_nonneg_of_le (fun i =>
    add_nonneg (integral_nonneg (positive (branch i))) (sq_nonneg (ceiling (branch i)))) he hr
  refine ⟨hg,(hg.tsum_le_tsum he hr).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht (mul_nonneg (by norm_num) (cost_pos _).le)

end LeanLibrary.StandardTraceIntegral
