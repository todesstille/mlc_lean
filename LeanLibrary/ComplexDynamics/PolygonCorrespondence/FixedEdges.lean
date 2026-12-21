module

public import LeanLibrary.ComplexDynamics.PolygonCorrespondence.Trace

/-! PolygonCorrespondence — FixedEdges. -/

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

theorem upper_band (hx : x ∈ Icc (1/16:ℝ) (1/8)) (hy : y ∈ Icc x (1-x)) :
    column x y ∈ layer 0 := by
  obtain ⟨hl,hu⟩ := hx
  obtain ⟨ha,hb⟩ := hy
  simp only [layer,mem_ofPred_eq,column,Nat.cast_zero,level,zero_mul,neg_zero,Real.exp_zero]
  exact ⟨hl,by linarith,ha,hb,Or.inl trivial⟩

theorem roof_bound (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hn : 2 ≤ N) (hm : Mark T N) (hc : Control T (F ∘ D) roof 1 t)
    (hr : ∀ w ∈ layer 0, dist (D w) v ≤ R) :
    ‖cross F D v (1/8) (1/8) (7/8)‖ ≤ t*R := by
  have hh (x) (hx : x ∈ Icc (1/8:ℝ) (7/8)) : column (1/8) x ∈ layer 0 :=
    upper_band (by norm_num) ⟨hx.1,by linarith [hx.2]⟩
  refine piece (φ:=fun x => loc 1 (roofLaw x)) (g:=roofLaw) ha hf (cross_speed _)
    hc one_pos (by norm_num) (roof_strip (shoulder_small hn)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    apply on_top
    unfold roofLaw
    constructor <;> linarith [hx.1,hx.2]
  · intro x hx
    rw [← loc_eq]
    exact hm.roof x hx
  · exact fun x hx => ⟨layer_slit _ (hh x hx),hr _ (hh x hx)⟩
  · intro x _ y _ hxy
    exact width_dist (by unfold roofLaw;linarith) _
  · norm_num [roofLaw]

def left (b : Bool) : ℝ := if b then 9/16 else 1/16
def right (b : Bool) : ℝ := if b then 15/16 else 7/16
def transverse (η : ℝ) (b : Bool) (x : ℝ) := edge b (shelfLaw η (edge b x))

theorem shelf_bound (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hn : 2 ≤ N) (hm : Mark T N)
    (hc : Control T (F ∘ D) (shelf (shoulderLevel N) b₀) (shoulderLevel N) t)
    (hr : ∀ w ∈ layer 0, dist (D w) v ≤ R) :
    ‖cross F D v (1/16) (left b₀) (right b₀)‖ ≤ t*R := by
  have he := shoulder_pos N
  have hh (x) (hx : x ∈ Icc (left b₀) (right b₀)) :
      edge b₀ x ∈ Icc (1/16:ℝ) (7/16) ∧ column (1/16) x ∈ layer 0 := by
    refine ⟨?_,upper_band (by norm_num) ?_⟩ <;> cases b₀ <;>
      simp only [left,right,edge,Bool.false_eq_true,ite_true,ite_false,mem_Icc] at * <;>
      constructor <;> linarith [hx.1,hx.2]
  refine piece (φ:=fun x => loc (shoulderLevel N) (transverse (shoulderLevel N) b₀ x))
    (g:=transverse (shoulderLevel N) b₀) ha hf (cross_speed _)
    hc he (by cases b₀ <;> norm_num [left,right]) (shelf_strip (shoulder_small hn)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    apply on_shoulder he
    have hu := (hh x hx).1
    unfold shelfLaw
    exact ⟨mul_nonneg he.le (by linarith [hu.1]),
      mul_le_of_le_one_right he.le (by linarith [hu.2])⟩
  · intro x hx
    have hw := hm.shelf b₀ _ (hh x hx).1
    rw [show edge b₀ (edge b₀ x) = x by cases b₀ <;> simp [edge],loc_eq (1/16)] at hw
    exact hw
  · exact fun x hx => ⟨layer_slit _ (hh x hx).2,hr _ (hh x hx).2⟩
  · intro x _ y _ hxy
    apply width_dist
    cases b₀ <;> simp [transverse,edge,shelfLaw] <;> nlinarith [mul_le_mul_of_nonneg_left hxy he.le]
  · cases b₀ <;> simp [left,right,transverse,edge,shelfLaw] <;> ring

theorem three (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hn : 2 ≤ N) (hm : Mark T N) {r : Bool → ℕ → ℝ} {s : Bool → ℝ}
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ D) K r s t)
    (hr : ∀ w ∈ layer 0, dist (D w) v ≤ R) :
    ‖fixed F D v‖ ≤ (s false+s true+t)*R := by
  have he := roof_bound ha hf hn hm hc.upper hr
  have hl := shelf_bound ha hf hn hm (hc.short false) hr
  have hu := shelf_bound ha hf hn hm (hc.short true) hr
  unfold fixed
  refine (norm_sub_le ..).trans ((add_le_add ((norm_sub_le ..).trans
    (add_le_add he hl)) hu).trans (le_of_eq ?_))
  ring

end LeanLibrary.PolygonCorrespondence
