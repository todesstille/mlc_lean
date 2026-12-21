module

public import LeanLibrary.ComplexDynamics.PanelSummation.Rows

/-! PanelSummation — Series. -/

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

theorem scale_pos (hp : 1 ≤ P) : 0 < scale R P := by
  have hh : 0 < P := by linarith
  unfold scale
  positivity

theorem root_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √(u*v) ≤ u+v := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg hu hv,by nlinarith [mul_nonneg hu hv]⟩

theorem absolute (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) {B : 𝓕 → ℂ → ℂ} (hb : ∀ d, Formula α z d (B d)) :
    Summable (fun x : 𝓕 × ℕ => ‖row R x.1 (B x.1 0) x.2‖) := by
  refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun d =>
    (rows R h hp hp' hw (hb d)).1,?_⟩
  have hc := (areas R).1.add (model_areas R).1
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
    (fun d => (rows R h hp hp' hw (hb d)).2.trans ?_) (hc.mul_left
      (WindowProducts.factor * scale R P))
  exact mul_le_mul_of_nonneg_left (root_le (area_nonneg _) (area_nonneg _))
    (mul_pos WindowProducts.factor_pos (scale_pos R hp')).le

def mass (d : 𝓕) (v : ℂ) := ∑' k, row R d v k

theorem mass_bound (h : Geometry (beta α z) (face α e) P Q)
    (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hw : width R ≤ 1/2) (hb : Formula α z d B) :
    ‖mass R d (B 0)‖ ≤
      WindowProducts.factor * scale R P * √(area (patch R d)*area (domain d)) := by
  obtain ⟨hs,he⟩ := rows R h hp hp' hw hb
  exact (norm_tsum_le_tsum_norm hs).trans he

end LeanLibrary.PanelSummation
