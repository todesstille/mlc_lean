module

public import LeanLibrary.ComplexDynamics.PanelSlopes.Result

/-! Absolute reindexing of the uncorrected contour discrepancies. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelCancellation











open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays LeanLibrary.SlopeReindexing
open LeanLibrary.PhysicalSheetOrbit hiding level
open LeanLibrary.PhysicalRayPanels LeanLibrary.SideRectangles
open LeanLibrary.PolygonCorrespondence
variable {c e M z w : ℂ} {p n m k : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V) (b : Bool)
variable {K : Set ℂ}

open LeanLibrary.PanelCorrespondence
open LeanLibrary.WindowSlices
variable {E : ℂ → ℂ →L[ℝ] ℂ} {a s t : ℝ}

open LeanLibrary.PanelRoofs hiding paired
open LeanLibrary.DyadicContours LeanLibrary.ModelLayers LeanLibrary.PanelIntegrals
variable {x : ℝ}
open LeanLibrary.SheetRayFormula

open LeanLibrary.PanelSlopes

theorem roof_control (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ d : 𝓕, ‖trace R b d 0 (level (0:ℕ))‖ ≤ B) ∧
      Summable (fun d => side R b d 0) := by
  let K := window (1/16) (1/8) 0 1
  have hh : K ⊆ OrderedExteriorLift.half := CompactSheetCosts.in_half (by norm_num)
  have hc : ratio R ≤ 1 := by linarith [small R]
  obtain ⟨B,r,hB,hr,hn,h⟩ := upper_bounds R (low R) hc (compact ..) hh he
  have hv (d : 𝓕) (x : ℝ) (hx : x ∈ Icc (level (0:ℕ)) (2*level (0:ℕ))) :
      ‖trace R b d 0 x‖ ≤ B ∧ ‖term R b d 0 x‖ ≤ r d * ‖speed 0 b‖ := by
    have hu := (layer_slit _ (track_layer b hx)).2
    rw [at_zero] at hx
    have hm : track 0 b x ∈ K :=
      mem.mpr ⟨by rw [track,loc_re]; exact ⟨hx.1,by linarith [hx.2]⟩,hu.1.le,hu.2.le⟩
    have ht : ratio R ≤ (axial (R.m+1) 0 b x).re := by
      rw [axial,loc_re,ratio]
      simpa only [heightLaw,shoulderLevel,show (8:ℝ)*(1/16)=2⁻¹ by norm_num,inv_pow] using power_order (R.m+1) (by norm_num) hx.1
    have hl := h d _ (axial_zero R b (x:=x) (by linarith [hx.1]) (by linarith [hx.2])) ht _ hm
    rw [term,norm_mul]
    exact ⟨hl.1,mul_le_mul_of_nonneg_right hl.2 (norm_nonneg _)⟩
  have hp : level (0:ℕ) ≤ 2*level (0:ℕ) := by rw [at_zero];norm_num
  refine ⟨B,hB,fun d => (hv d _ (left_mem_Icc.mpr hp)).1,?_⟩
  apply Summable.of_norm_bounded ((hr.mul_right ‖speed 0 b‖).mul_right
    |2*level (0:ℕ)-level (0:ℕ)|)
  intro d
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  exact (hv d x ((uIcc_of_le hp) ▸ uIoc_subset_uIcc hx)).2

end LeanLibrary.PanelCancellation
