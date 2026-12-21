module

public import LeanLibrary.ComplexDynamics.PanelSupply.Result

/-! Contour estimates with a separate physical trace on each model arc. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PanelIntegrals




open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
open LeanLibrary.CorrectedContours LeanLibrary.SideRectangles LeanLibrary.ExteriorPiece
open LeanLibrary.PhysicalSideBounds

variable {N k n j : ℕ} {a b d l x y R t η : ℝ} {D F T : ℂ → ℂ} {g : ℝ → ℝ}
variable {v u : ℂ} {γ φ : ℝ → ℂ} {K : Set ℂ} {b₀ : Bool}

open LeanLibrary.PolygonCorrespondence
open LeanLibrary.PhysicalSquareSum
variable {r : Bool → ℕ → ℝ} {s : Bool → ℝ}

open LeanLibrary.DyadicContours LeanLibrary.PanelSupply LeanLibrary.PhysicalRayPanels
variable {S : ℂ → ℂ}

/-- The trace S is evaluated on the physical path, while the
differential uses only the model path. -/
def part (S D : ℂ → ℂ) (v : ℂ) (φ γ : ℝ → ℂ) (u : ℂ) (a b : ℝ) :=
  corrected (S ∘ φ) (D ∘ γ) (fun x => deriv D (γ x)*u) v a b

theorem join_at (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hu : ∀ x, HasDerivAt γ u x) (hs : MapsTo γ (Icc a b) slit)
    (hp : MapsTo φ (Icc a b) panel) (hc : Continuous φ) (v : ℂ) (hx : x ∈ Icc a b) :
    part S D v φ γ u a x + part S D v φ γ u x b = part S D v φ γ u a b :=
  CorrectedIntegrals.join (hf.comp hc.continuousOn hp)
    (traces ha continuous_id hu hs).2 v _ hx

theorem piece_cost (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hu : ∀ x, HasDerivAt γ u x) (hc : Control code (S ∘ PanelSupply.read) K t d)
    (ht : 0 < t) (hab : a ≤ b) (hs : K ⊆ strip η)
    (hp : ∀ x ∈ Icc a b, φ x ∈ closure K)
    (hm : ∀ x ∈ Icc a b, 0 < (φ x).re) (hφ : Continuous φ)
    (hr : ∀ x ∈ Icc a b, γ x ∈ slit ∧ dist (D (γ x)) v ≤ R)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → dist (φ x) (φ y) = g y-g x)
    (he : g b - g a = t) :
    ‖part S D v φ γ u a b‖ ≤ d*R := by
  have hh : MapsTo φ (Icc a b) panel := fun x hx =>
    side_closed (hs.trans included) (hp x hx) (hm x hx)
  have ht' := (traces ha continuous_id hu (fun x hx => (hr x hx).1)).2
  have hw : CorrectedIntegrals.Data (S ∘ φ) (D ∘ γ) (fun x => deriv D (γ x)*u)
      v (fun x => d/t*g x) R a b := by
    refine ⟨hab,hf.comp hφ.continuousOn hh,ht',fun x hx =>
      (ha (γ x) (hr x hx).1).differentiableAt.hasDerivAt.comp x (hu x),
      fun x hx => (hr x hx).2,?_⟩
    intro x hx y hy hxy
    simpa only [comp_apply,hd x hx y hy hxy,mul_sub] using
      PanelSupply.get hc (hp x hx) (hh hx) (hp y hy) (hh hy)
  have h := CorrectedIntegrals.estimate hw
  rw [← mul_sub,he,div_mul_cancel₀ _ ht.ne'] at h
  exact h

end LeanLibrary.PanelIntegrals
