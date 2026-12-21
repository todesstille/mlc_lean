module

public import LeanLibrary.ComplexDynamics.PanelIntegrals.Result

/-! Summation of the new physical contour charges and the remaining mean identity. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelSummation





open Complex Function Set Filter Metric MeasureTheory TauCeti Topology
open LeanLibrary.PhysicalSheetOrbit LeanLibrary.PhysicalRayPanels LeanLibrary.PanelSeparation
open LeanLibrary.CanonicalRays LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk
open LeanLibrary.ExteriorPolygon LeanLibrary.ExteriorSheets LeanLibrary.PeriodTiles
open LeanLibrary.SheetRayFormula LeanLibrary.PanelIntegrals LeanLibrary.PolygonCorrespondence
open LeanLibrary.PeriodExtension LeanLibrary.PeriodDefect LeanLibrary.MarkedLogTransfer
open LeanLibrary.ModelSquareSum
variable {c e M z : ℂ} {p : ℕ} {V B : ℂ → ℂ}
local notation "𝓕" => Family e p M V (seriesAt e)
variable (R : TraceData c e p M V)
variable {α : ℚ} {P Q : ℝ} {d : Family e p M V (seriesAt e)}

/-- Corrected row integrals, centered at the tip of each model sheet. -/
def row (d : 𝓕) (v : ℂ) (k : ℕ) :=
  charge (R.m+1) (panelMap R d) (branch d) v k

def scale (P : ℝ) := √((R.m+1:ℕ):ℝ)*P

theorem rows (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) (hb : Formula α z d B) :
    Summable (fun k => ‖row R d (B 0) k‖) ∧
      ∑' k, ‖row R d (B 0) k‖ ≤
        WindowProducts.factor * scale R P * √(area (patch R d)*area (domain d)) := by
  obtain ⟨r,s,t,hd⟩ := PanelSupply.bounds R d hw
  have hn : 2 ≤ R.m+1 := Tuning.wake_long R.data.wake
  obtain ⟨_,_,_,hr⟩ := ModelSquareSum.estimate h R.data.target hp hb
  obtain ⟨hs,he⟩ := WindowProducts.estimate h R.data.target hp hp' hb hd
    (by omega : 1 ≤ R.m+1)
  have hh (k : ℕ) : ‖row R d (B 0) k‖ ≤
      34*WindowProducts.product (R.m+1) P r s t (branch d) k := by
    refine (charge_bound (sheet d).analytic (panel_cont R d) hn hd (hr k)).trans (le_of_eq ?_)
    unfold WindowProducts.product
    ring
  have hl := hs.mul_left (34:ℝ)
  have ha := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hl
  refine ⟨ha,(ha.tsum_le_tsum hh hl).trans ?_⟩
  rw [tsum_mul_left]
  exact he

include R in
theorem model_areas : Summable (fun d : 𝓕 => area (domain d)) ∧
    ∑' d : 𝓕, area (domain d) ≤ 2*Real.pi*M.re := by
  let _ : Countable 𝓕 := ExteriorSheets.countable R.A.chart R.A.critical R.A.linear rfl
  have hh := ExteriorSheets.separate R.A.chart R.A.critical R.A.linear rfl
  exact hh.area_bound (log_positive rfl R.A.linear.expands)
    (fun d => (open_domain R.A.chart d).measurableSet)

end LeanLibrary.PanelSummation
