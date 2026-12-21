module

public import LeanLibrary.ComplexDynamics.PanelCorrespondence.Result

/-! Exact pairing and summability for the physical roof and both shelves. -/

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

def cap (d : 𝓕) := ∫ x in (1/8:ℝ)..(7/8:ℝ),
  coeff R d (loc 1 (roofLaw x)) (column (1/8) x) * I

def ledge (d : 𝓕) := ∫ x in left b..right b,
  coeff R d (loc (ratio R) (transverse (ratio R) b x)) (column (1/16) x) * I

def start (b : Bool) : ℝ := if b then 1/2 else 0

theorem cover (b : Bool) :
    start b + 1/2*(1/8) = left b ∧ start b + 1/2*(7/8) = right b := by
  cases b <;> norm_num [start,left,right]

theorem model_match (x : ℝ) :
    column (1/16) (start b + 1/2*x) = halve b (column (1/8) x) := by
  apply Complex.ext
  · rw [halve_re];norm_num [column]
  · rw [halve_im];cases b <;> simp [column,start,BinaryRayOrder.digit] <;> ring

theorem physical_match (x : ℝ) :
    loc (ratio R) (transverse (ratio R) b (start b + 1/2*x)) =
      down R b (loc 1 (roofLaw x)) := by
  cases b <;> simp [down,transverse,edge,shelfLaw,roofLaw,start] <;> ring

theorem in_panel (hx : s ∈ Icc (1/8:ℝ) (7/8)) : loc 1 (roofLaw s) ∈ panel := by
  simp only [panel,mem_ofPred_eq,loc_re,loc_im,roofLaw,mem_Icc]
  exact ⟨one_pos,le_rfl,by linarith [hx.1],by linarith [hx.2]⟩

theorem paired (d : 𝓕) : ledge R b d = cap R (reorder R.A (d,b)) := by
  rw [ledge,← (cover b).1,← (cover b).2,← intervalIntegral.smul_integral_comp_add_mul,
    ← intervalIntegral.integral_smul,cap]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le (by norm_num)] at hx
  dsimp only
  rw [physical_match,model_match,coeff_step R b d (in_panel hx)
    (show 0 < (column (1/8) x).re by norm_num [column]),Complex.real_smul]
  push_cast
  ring

end LeanLibrary.PanelRoofs
