module

public import LeanLibrary.ComplexDynamics.PanelCancellation.Result

/-! Compare the two contour evaluations and retain all endpoint primitives. -/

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

def endpoint (d : 𝓕) (v w z : ℂ) := err R d w z * (branch d z - v)

theorem compare (d : 𝓕) (v : ℂ) (ha : a ≤ t)
    (hu : ∀ x, HasDerivAt γ u x) (hg : MapsTo γ (Icc a t) slit)
    (hc : Continuous φ) (hp : MapsTo φ (Icc a t) panel) :
    part (panelMap R d) (branch d) v φ γ u a t -
      segment R.Y (branch d) v γ u a t =
      (∫ x in a..t, coeff R d (φ x) (γ x) * u) -
        endpoint R d v (φ t) (γ t) + endpoint R d v (φ a) (γ a) := by
  obtain ⟨hy,hd⟩ := traces (sheet d).analytic R.Y.continuous hu hg
  have hh := (panel_cont R d).comp hc.continuousOn hp
  have he : (∫ x in a..t, coeff R d (φ x) (γ x)*u) =
      (∫ x in a..t, ((panelMap R d) ∘ φ) x * (deriv (branch d) (γ x)*u)) -
      (∫ x in a..t, (R.Y ∘ branch d ∘ γ) x * (deriv (branch d) (γ x)*u)) := by
    refine Eq.trans ?_ (intervalIntegral.integral_sub (μ:=volume) ((hh.mul hd).intervalIntegrable_of_Icc ha)
      ((hy.mul hd).intervalIntegrable_of_Icc ha))
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    simp only [coeff,err,(R.A.full d).eq (hg hx),← CompactSheetCosts.on_slit R.A d (hg hx),
      comp_apply,sub_mul,mul_assoc]
  rw [part,CorrectedContours.segment,corrected,corrected,he]
  simp only [comp_apply,endpoint,err,(R.A.full d).eq (hg (left_mem_Icc.mpr ha)),
    (R.A.full d).eq (hg (right_mem_Icc.mpr ha)),sub_mul]
  abel

end LeanLibrary.PanelEndpoints
