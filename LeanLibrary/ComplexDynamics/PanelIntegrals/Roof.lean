module

public import LeanLibrary.ComplexDynamics.PanelIntegrals.Path

/-! PanelIntegrals — Roof. -/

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

def roofPart (S D : ℂ → ℂ) (v : ℂ) :=
  part S D v (fun x => loc 1 (roofLaw x)) (column (1/8)) I

def shelfPart (N : ℕ) (b : Bool) (S D : ℂ → ℂ) (v : ℂ) :=
  part S D v (fun x => loc (shoulderLevel N) (transverse (shoulderLevel N) b x)) (column (1/16)) I

def stationary (N : ℕ) (S D : ℂ → ℂ) (v : ℂ) :=
  roofPart S D v (1/8) (7/8) -
  shelfPart N false S D v (PolygonCorrespondence.left false) (PolygonCorrespondence.right false) -
  shelfPart N true S D v (PolygonCorrespondence.left true) (PolygonCorrespondence.right true)

theorem roof_bound (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hn : 2 ≤ N) (hc : Control code (S ∘ PanelSupply.read) roof 1 t)
    (hr : ∀ w ∈ layer 0, dist (D w) v ≤ R) :
    ‖roofPart S D v (1/8) (7/8)‖ ≤ t*R := by
  have hh (x) (hx : x ∈ Icc (1/8:ℝ) (7/8)) : column (1/8) x ∈ layer 0 :=
    upper_band (by norm_num) ⟨hx.1,by linarith [hx.2]⟩
  refine piece_cost (φ:=fun x => loc 1 (roofLaw x)) (g:=roofLaw) ha hf (cross_speed _)
    hc one_pos (by norm_num) (roof_strip (shoulder_small hn)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    apply on_top
    unfold roofLaw
    constructor <;> linarith [hx.1,hx.2]
  · intro x _;simp
  · unfold roofLaw loc;fun_prop
  · exact fun x hx => ⟨layer_slit _ (hh x hx),hr _ (hh x hx)⟩
  · intro x _ y _ hxy
    exact width_dist (by unfold roofLaw;linarith) _
  · norm_num [roofLaw]

theorem shelf_bound (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hn : 2 ≤ N)
    (hc : Control code (S ∘ PanelSupply.read) (shelf (shoulderLevel N) b₀) (shoulderLevel N) t)
    (hr : ∀ w ∈ layer 0, dist (D w) v ≤ R) :
    ‖shelfPart N b₀ S D v (PolygonCorrespondence.left b₀) (PolygonCorrespondence.right b₀)‖ ≤ t*R := by
  have he := shoulder_pos N
  have hh (x) (hx : x ∈ Icc (PolygonCorrespondence.left b₀) (PolygonCorrespondence.right b₀)) :
      edge b₀ x ∈ Icc (1/16:ℝ) (7/16) ∧ column (1/16) x ∈ layer 0 := by
    refine ⟨?_,upper_band (by norm_num) ?_⟩ <;> cases b₀ <;>
      simp only [PolygonCorrespondence.left,PolygonCorrespondence.right,edge,Bool.false_eq_true,ite_true,ite_false,mem_Icc] at * <;>
      constructor <;> linarith [hx.1,hx.2]
  refine piece_cost (φ:=fun x => loc (shoulderLevel N) (transverse (shoulderLevel N) b₀ x))
    (g:=transverse (shoulderLevel N) b₀) ha hf (cross_speed _)
    hc he (by cases b₀ <;> norm_num [PolygonCorrespondence.left,PolygonCorrespondence.right]) (shelf_strip (shoulder_small hn)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    apply on_shoulder he
    have hu := (hh x hx).1
    unfold shelfLaw
    exact ⟨mul_nonneg he.le (by linarith [hu.1]),
      mul_le_of_le_one_right he.le (by linarith [hu.2])⟩
  · intro x _;simpa using he
  · cases b₀ <;> simp only [transverse,edge,shelfLaw,loc,Bool.false_eq_true,ite_true,ite_false] <;> fun_prop
  · exact fun x hx => ⟨layer_slit _ (hh x hx).2,hr _ (hh x hx).2⟩
  · intro x _ y _ hxy
    apply width_dist
    cases b₀ <;> simp [transverse,edge,shelfLaw] <;> nlinarith [mul_le_mul_of_nonneg_left hxy he.le]
  · cases b₀ <;> simp [PolygonCorrespondence.left,PolygonCorrespondence.right,transverse,edge,shelfLaw] <;> ring

theorem three (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hn : 2 ≤ N) {r : Bool → ℕ → ℝ} {s : Bool → ℝ}
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) code (S ∘ PanelSupply.read) K r s t)
    (hr : ∀ w ∈ layer 0, dist (D w) v ≤ R) :
    ‖stationary N S D v‖ ≤ (s false+s true+t)*R := by
  have he := roof_bound ha hf hn hc.upper hr
  have hl := shelf_bound ha hf hn (hc.short false) hr
  have hu := shelf_bound ha hf hn (hc.short true) hr
  unfold stationary
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add he hl)) hu).trans (le_of_eq ?_))
  ring

end LeanLibrary.PanelIntegrals
