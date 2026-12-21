module

public import LeanLibrary.ComplexDynamics.StandardTraceIntegral.Density

/-! StandardTraceIntegral — Upper. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StandardTraceIntegral

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.CanonicalRays LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets
open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
open LeanLibrary.ModelLayers LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion
open LeanLibrary.PeriodTiles LeanLibrary.ModelSquareSum
variable {k m l : ℕ} {s X : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}
variable {x y w : ℂ}

open LeanLibrary.StandardTraceSpeeds

def topSet := {z ∈ closure polygon | 1/32 ≤ z.re}

theorem top_layers (hx : x ∈ topSet) : x ∈ layer 0 ∨ x ∈ layer 1 := by
  have hs : polygon ⊆ {w : ℂ | w.re ≤ 1/8 ∧ w.re ≤ w.im ∧ w.im ≤ 1-w.re ∧
      (1/16 ≤ w.re ∨ |w.im-1/2| ≤ w.re)} := by
    rintro w ⟨_,hw,hi,hj,hk⟩
    unfold SquaringPolygon.height at *
    exact ⟨hw.le,hi.le,hj.le,hk.imp (by intro h; linarith) LT.lt.le⟩
  obtain ⟨hr,hh,hk,hl⟩ := closure_minimal hs ((isClosed_le continuous_re continuous_const).inter
    ((isClosed_le continuous_re continuous_im).inter
    ((isClosed_le continuous_im (continuous_const.sub continuous_re)).inter
    ((isClosed_le continuous_const continuous_re).union
    (isClosed_le (continuous_im.sub continuous_const).abs continuous_re))))) hx.1
  by_cases hp : 1/16 ≤ x.re
  · left
    norm_num [layer,level]
    exact ⟨hp,hr,hh,hk⟩
  · right
    have hg : level 1 = 1/32 := by
      have h := level_step 0
      rw [zero_add,show level 0 = 1/16 by norm_num [level]] at h
      linarith
    norm_num [layer,hg]
    exact ⟨hx.2,by linarith,hh,hk,hl.resolve_left hp⟩

def ceiling (D : ℂ → ℂ) := 128*(scale D 0 + scale D 1)

theorem top_point (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hx : x ∈ topSet) :
    ‖deriv D x‖ ≤ ceiling D ∧ dist (D x) (D (path 0 0)) ≤ scale D 0 + scale D 1 := by
  have hh : path 0 0 ∈ layer 0 := by norm_num [path,layer,level]
  have hg : path 0 0 ∈ layer 1 :=
    on_layer (k:=0) (by norm_num) (by norm_num)
  have he : width 1 = 1/128 := by
    have h := level_step 0
    rw [zero_add,show level 0 = 1/16 by norm_num [level]] at h
    unfold width
    rw [Nat.cast_one]
    linarith
  have hf : width 0 = 1/64 := by norm_num [width,level]
  rcases top_layers hx with hx|hx
  · have hs := speed_bound ha hi hx
    rw [hf] at hs
    exact ⟨by unfold ceiling;linarith [nonneg D 1, nonneg D 0],
      (diameter_bound ha hi hx hh).trans (le_add_of_nonneg_right (nonneg ..))⟩
  · have hs := speed_bound ha hi hx
    rw [he] at hs
    exact ⟨by unfold ceiling;linarith [nonneg D 0],
      (diameter_bound ha hi hx hg).trans (le_add_of_nonneg_left (nonneg ..))⟩

theorem top_pair (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hx : x ∈ topSet) (hy : y ∈ topSet) :
    ‖deriv D x‖ ≤ ceiling D ∧ dist (D x) (D y) ≤ ceiling D := by
  obtain ⟨hd,hx⟩ := top_point ha hi hx
  refine ⟨hd,(dist_triangle_right _ _ (D (path 0 0))).trans ?_⟩
  unfold ceiling
  linarith [(top_point ha hi hy).2,nonneg D 0,nonneg D 1]

end LeanLibrary.StandardTraceIntegral
