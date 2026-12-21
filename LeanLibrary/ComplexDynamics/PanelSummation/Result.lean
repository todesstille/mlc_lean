module

public import LeanLibrary.ComplexDynamics.PanelSummation.Series

/-! PanelSummation — Result. -/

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

/-- The remaining identity concerns only the total signed trace.
The area comparison does not require the old and new trace integrals
to coincide individually on any sheet. -/
def Mean (B : 𝓕 → ℂ → ℂ) :=
  HasSum (fun d => mass R d (B d 0)) (2*I*((Real.pi:ℂ)*(R.P-M)))

theorem comparison (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) {B : 𝓕 → ℂ → ℂ} (hb : ∀ d, Formula α z d (B d))
    (hm : Mean R B) :
    Pair R.P M (4*(WindowProducts.factor / 2)^2*(scale R P)^2) := by
  have he := PeriodIntegrals.sum_cost (fun _ => area_nonneg _) (fun _ => area_nonneg _)
    (areas R) (model_areas R) (mul_pos WindowProducts.factor_pos (scale_pos R hp')).le
    hm (fun d => mass_bound R h hp hp' hw (hb d))
  rw [norm_mul,norm_mul,norm_I,mul_one,Complex.norm_ofNat] at he
  rw [show 4*(WindowProducts.factor/2)^2*(scale R P)^2 =
    4*((WindowProducts.factor/2)*scale R P)^2 by ring]
  apply PeriodIntegrals.summed_square (log_positive rfl R.A.linear.expands)
    (log_positive rfl R.linear.expands)
  linarith

end LeanLibrary.PanelSummation
