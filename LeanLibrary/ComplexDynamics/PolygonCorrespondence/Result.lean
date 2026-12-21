module

public import LeanLibrary.ComplexDynamics.PolygonCorrespondence.FixedEdges

/-! PolygonCorrespondence — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PolygonCorrespondence

open Complex Function Set Filter Metric MeasureTheory TopologicalSpace TauCeti Green Topology
open LeanLibrary.TrapezoidIntegral LeanLibrary.TrapezoidGreen LeanLibrary.TrapezoidTransport
open LeanLibrary.CorrectedIntegrals LeanLibrary.ExteriorPolygon
open LeanLibrary.SheetRayFormula LeanLibrary.ModelLayers LeanLibrary.ModelSquareSum
open LeanLibrary.CorrectedContours LeanLibrary.SideRectangles LeanLibrary.ExteriorPiece
open LeanLibrary.PhysicalSideBounds

variable {N k n j : ℕ} {a b d l x y R t η : ℝ} {D F T : ℂ → ℂ} {g : ℝ → ℝ}
variable {v u : ℂ} {γ φ : ℝ → ℂ} {K : Set ℂ} {b₀ : Bool}

theorem power_order (N : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    heightLaw N a ≤ heightLaw N b := by
  unfold heightLaw
  exact pow_le_pow_left₀ (by positivity) (by linarith) N

/-- A dyadic interval of physical height has normalised cost d, regardless
of the exponent N and of the real length of its model parametrisation. -/
theorem sloping (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hu : ∀ x, HasDerivAt γ u x) (hn : 2 ≤ N)
    (hc : Control T (F ∘ D) (SideRectangles.vertical (shoulderLevel N) b₀ (tick n))
      (tick n) d)
    (hp : 0 ≤ a) (hab : a ≤ b)
    (hl : heightLaw N a = tick n) (hh : heightLaw N b = 2*tick n)
    (hm : ∀ x ∈ Icc a b, traceAt T (shoulderLevel N)
      (loc (heightLaw N x) (edge b₀ (base (shoulderLevel N) (tick n)))) (γ x))
    (hr : ∀ x ∈ Icc a b, γ x ∈ slit ∧ dist (D (γ x)) v ≤ R) :
    ‖segment F D v γ u a b‖ ≤ d*R := by
  refine piece (φ:=fun x => loc (heightLaw N x) (edge b₀ (base (shoulderLevel N) (tick n))))
    (g:=heightLaw N) ha hf hu hc (tick_pos n) hab
    (vertical_strip (shoulder_pos N) (shoulder_small hn) (tick_half n)) ?_ hm hr ?_ ?_
  · intro x hx
    apply limit_point (tick_pos n)
    exact ⟨hl.ge.trans (power_order _ hp hx.1),
      (power_order _ (hp.trans hx.1) hx.2).trans hh.le⟩
  · intro x hx y _ hxy
    exact height_dist (power_order _ (hp.trans hx.1) hxy) _
  · rw [hl,hh]
    ring

end LeanLibrary.PolygonCorrespondence
