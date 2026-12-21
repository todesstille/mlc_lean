module

public import LeanLibrary.ComplexDynamics.PanelIntegrals.Roof

/-! PanelIntegrals — Axial. -/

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

def axial (N k : ℕ) (b : Bool) (x : ℝ) :=
  loc (heightLaw N x) (edge b (if k = 0 then 0 else shoulderLevel N))

theorem axial_cont (N k : ℕ) (b : Bool) : Continuous (axial N k b) := by
  unfold axial loc heightLaw
  fun_prop

theorem axial_maps (hn : 2 ≤ N) (hp : 0 ≤ a)
    (hl : heightLaw N a = 2*tick (k*N+j)) (hh : heightLaw N b = 2*tick (k*N)) :
    MapsTo (axial N k b₀) (Icc a b) panel := by
  intro x hx
  have ha := power_order N hp hx.1
  have hb := power_order N (hp.trans hx.1) hx.2
  simp only [axial,panel,mem_ofPred_eq,loc_re,loc_im]
  refine ⟨by linarith [tick_pos (k*N+j)],by linarith [tick_half (k*N)],?_⟩
  have he := shoulder_pos N
  have hs := shoulder_small hn
  cases b₀ <;> by_cases hk : k = 0 <;> simp [hk,edge,mem_Icc] <;> constructor <;> linarith

theorem sloping (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hu : ∀ x, HasDerivAt γ u x) (hn : 2 ≤ N)
    (hc : Control code (S ∘ PanelSupply.read)
      (SideRectangles.vertical (shoulderLevel N) b₀ (tick (k*N+j))) (tick (k*N+j)) d)
    (hp : 0 ≤ a) (hab : a ≤ b) (hj : j < N)
    (hl : heightLaw N a = tick (k*N+j)) (hh : heightLaw N b = 2*tick (k*N+j))
    (hr : ∀ x ∈ Icc a b, γ x ∈ slit ∧ dist (D (γ x)) v ≤ R) :
    ‖part S D v (axial N k b₀) γ u a b‖ ≤ d*R := by
  refine piece_cost (g:=heightLaw N) ha hf hu hc (tick_pos _) hab
    (vertical_strip (shoulder_pos N) (shoulder_small hn) (tick_half _)) ?_ ?_ (axial_cont ..) hr ?_ ?_
  · intro x hx
    unfold axial
    rw [← base_value (k:=k) hj]
    apply limit_point (tick_pos _)
    exact ⟨hl.ge.trans (power_order _ hp hx.1),
      (power_order _ (hp.trans hx.1) hx.2).trans hh.le⟩
  · intro x hx
    rw [axial,loc_re]
    exact (tick_pos _).trans_le (hl.ge.trans (power_order _ hp hx.1))
  · intro x hx y _ hxy
    exact height_dist (power_order _ (hp.trans hx.1) hxy) _
  · rw [hl,hh]
    ring

end LeanLibrary.PanelIntegrals
