module

public import LeanLibrary.ComplexDynamics.PanelEndpoints.Lanes

/-! PanelEndpoints — Roof. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelEndpoints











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
variable {β : ℂ}

open LeanLibrary.PanelCancellation

open LeanLibrary.CorrectedIntegrals
open LeanLibrary.CorrectedContours hiding side
open LeanLibrary.PanelSlopes
variable {γ φ : ℝ → ℂ} {v u : ℂ}

theorem roof_eq (d : 𝓕) (v : ℂ) :
    roofPart (panelMap R d) (branch d) v (1/8) (7/8) -
      cross R.Y (branch d) v (1/8) (1/8) (7/8) =
      cap R d - endpoint R d v (loc 1 (roofLaw (7/8))) (column (1/8) (7/8))
      + endpoint R d v (loc 1 (roofLaw (1/8))) (column (1/8) (1/8)) := by
  apply compare R d v (γ:=column (1/8)) (φ:=fun x => loc 1 (roofLaw x))
    (by norm_num) (cross_speed _) _ _ (fun _ hx => in_panel hx)
  · intro x hx
    exact ⟨by norm_num [column],show 0 < x by linarith [hx.1],show x < 1 by linarith [hx.2]⟩
  · unfold loc roofLaw;fun_prop

theorem shelf_eq (d : 𝓕) (v : ℂ) :
    shelfPart (R.m+1) b (panelMap R d) (branch d) v (left b) (right b) -
      cross R.Y (branch d) v (1/16) (left b) (right b) =
      ledge R b d - endpoint R d v (loc (ratio R) (transverse (ratio R) b (right b)))
        (column (1/16) (right b)) +
        endpoint R d v (loc (ratio R) (transverse (ratio R) b (left b)))
        (column (1/16) (left b)) := by
  refine compare R d v (γ:=column (1/16)) (φ:=fun x => loc (ratio R) (transverse (ratio R) b x))
    (by cases b <;> norm_num [left,right]) (cross_speed _) ?_ ?_ ?_
  · intro x hx
    cases b <;> simp only [mem_Icc,left,right,Bool.false_eq_true,ite_true,ite_false] at hx <;>
      exact ⟨by norm_num [column],show 0 < x by linarith [hx.1],show x < 1 by linarith [hx.2]⟩
  · cases b <;> simp [loc,transverse,edge,shelfLaw] <;> fun_prop
  · intro x hx
    have hh := low R
    have hs := small R
    simp only [panel,mem_ofPred_eq,loc_re,loc_im,mem_Icc]
    refine ⟨hh,by linarith,?_⟩
    cases b <;> simp [transverse,edge,shelfLaw,left,right] at hx ⊢ <;>
      constructor <;> nlinarith [hx.1,hx.2]

theorem stationary_eq (d : 𝓕) (v : ℂ) :
    stationary (R.m+1) (panelMap R d) (branch d) v -
      fixed R.Y (branch d) v = PanelRoofs.diff R d +
      ends R d v 0 - (lower R false d v 0 - lower R true d v 0) + ends R d v 1 := by
  have hh : 2*level 1 = 1/16 := by simpa [level] using (level_step 0).symm
  have h8 : heightLaw (R.m+1) (1/8) = 1 := by norm_num [heightLaw]
  have h16 : heightLaw (R.m+1) (1/16) = ratio R := by
    norm_num [ratio,heightLaw,shoulderLevel]
    rw [one_div,inv_pow]
  have ht := roof_eq R d v
  have hf := shelf_eq R false d v
  have hg := shelf_eq R true d v
  norm_num [lower,upper,ends,endAt,track,axial,edge,roofLaw,transverse,shelfLaw,
    TrapezoidIntegral.low,sign,origin,show level 0 = 1/16 by norm_num [level],hh,h8,h16,left,right,stationary,
    fixed,PanelRoofs.diff,show shoulderLevel (R.m+1) = ratio R from rfl,loc,column,Complex.mk_eq_add_mul_I] at ht hf hg ⊢
  linear_combination ht - hf - hg

end LeanLibrary.PanelEndpoints
