module

public import LeanLibrary.ComplexDynamics.PanelSlopes.Geometry

/-! PanelSlopes — Pair. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelSlopes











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
open LeanLibrary.CorrectedContours LeanLibrary.WindowSlices
variable {E : ℂ → ℂ →L[ℝ] ℂ} {a s t : ℝ}

open LeanLibrary.PanelRoofs
open LeanLibrary.DyadicContours LeanLibrary.ModelLayers LeanLibrary.PanelIntegrals
variable {x : ℝ}
open LeanLibrary.SheetRayFormula

theorem continued (d : 𝓕) (hx : 0 < x) (hu : x ≤ 1/8) :
    trace R b (reorder R.A (d,b)) 0 x = trace R b d 0 (x/2) ∧
    term R b (reorder R.A (d,b)) 0 x = term R b d 0 (x/2)/2 := by
  have hw := axial_zero R b hx hu
  have hz : 0 < (track 0 b x).re := by simpa [track] using hx
  unfold trace term
  rw [err_step R b d hw hz,coeff_step R b d hw hz,down_same,half_same,div_mul_eq_mul_div]
  exact ⟨rfl,rfl⟩

theorem switched (d : 𝓕) (hx : 0 < x) (hu : x ≤ 1/8) :
    trace R b (reorder R.A (d,!b)) 0 x = trace R (!b) d 1 (x/2) ∧
    term R b (reorder R.A (d,!b)) 0 x = term R (!b) d 1 (x/2)/2 := by
  have hw := axial_zero R b hx hu
  have hz : 0 < (track 0 b x).re := by simpa [track] using hx
  unfold trace term
  rw [err_step R (!b) d hw hz,coeff_step R (!b) d hw hz,down_switch R b 0,half_switch b 0,
    div_mul_eq_mul_div,speed_eq b 0]
  exact ⟨rfl,rfl⟩

theorem shift_lane (d : 𝓕) (n : ℕ) (hx : 0 < x) (hu : x ≤ 1/8) :
    trace R b (splice R.A b d n) 0 x = trace R (!b) d (n+1) (x/2^(n+1)) ∧
    term R b (splice R.A b d n) 0 x = term R (!b) d (n+1) (x/2^(n+1))/(2:ℂ)^(n+1) := by
  induction n generalizing x with
  | zero => simpa [splice] using switched R b d hx hu
  | succ n ih =>
    rw [splice]
    obtain ⟨ht,hc⟩ := continued R b (splice R.A b d n) hx hu
    obtain ⟨ht',hc'⟩ := ih (x:=x/2) (by positivity) (by linarith)
    rw [ht,hc,ht',hc',div_div,← pow_succ',div_div,← pow_succ]
    simp only [trace,term,axial,track,origin,sign,speed,Nat.succ_ne_zero,ite_false]
    exact ⟨trivial,trivial⟩

end LeanLibrary.PanelSlopes
