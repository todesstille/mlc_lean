module

public import LeanLibrary.ComplexDynamics.PanelRoofs.Edge

/-! PanelRoofs — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelRoofs











open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorPolygon LeanLibrary.PeriodTiles
open LeanLibrary.PeriodExtension LeanLibrary.ExteriorSheets LeanLibrary.BinarySheetShift
open LeanLibrary.DynamicalRays LeanLibrary.SlopeReindexing
open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.SideRectangles
open LeanLibrary.PolygonCorrespondence
variable {c e M z w : ℂ} {p n m k : ℕ} {V : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V) (b : Bool)
variable {K : Set ℂ}

open LeanLibrary.PanelCorrespondence
open LeanLibrary.CorrectedContours LeanLibrary.WindowSlices
variable {E : ℂ → ℂ →L[ℝ] ℂ} {a s t : ℝ}

theorem roof_sum (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E) : Summable (cap R) := by
  have hh : window (1/8) (1/8) (1/8) (7/8) ⊆ OrderedExteriorLift.half :=
    CompactSheetCosts.in_half (by norm_num)
  obtain ⟨_,r,_,hs,_,hr⟩ := upper_bounds R one_pos le_rfl (compact ..) hh he
  refine Summable.of_norm_bounded (hs.mul_right |(7/8:ℝ)-1/8|) (fun d => ?_)
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  have hx' := uIoc_subset_uIcc hx
  rw [uIcc_of_le (by norm_num)] at hx'
  rw [norm_mul,norm_I,mul_one]
  exact (hr d _ (in_panel hx') (by simp) _ (mem.mpr ⟨⟨le_rfl,le_rfl⟩,hx'⟩)).2

def diff (d : 𝓕) := cap R d - ledge R false d - ledge R true d

theorem cancel (he : HasWeakFDerivOn volume ⊤ (⇑R.Y) E) : HasSum (diff R) 0 := by
  have hh := roof_sum R he
  have ht := ((reorder R.A).summable_iff.mpr hh).prod.hasSum
  rw [← ((reorder R.A).summable_iff.mpr hh).tsum_prod,(show ∑' x, (cap R ∘ reorder R.A) x = ∑' d, cap R d from (reorder R.A).tsum_eq (cap R))] at ht
  have hd := hh.hasSum.sub ht
  rw [sub_self] at hd
  refine hd.congr_fun (fun d => ?_)
  simp only [diff,tsum_bool,comp_apply,paired]
  abel

end LeanLibrary.PanelRoofs
