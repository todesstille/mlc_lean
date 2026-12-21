module

public import LeanLibrary.ComplexDynamics.StandardTraceSpeeds.Path

/-! StandardTraceSpeeds — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.StandardTraceSpeeds

open Complex Function Set Filter Metric Topology MeasureTheory
open LeanLibrary.CanonicalRays LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets
open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
open LeanLibrary.ModelLayers LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion
open LeanLibrary.PeriodTiles LeanLibrary.ModelSquareSum
variable {k m l : ℕ} {s X : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}
variable {x y w : ℂ}

theorem differentiate (ha : AnalyticOnNhd ℂ D slit) (hs : |s| ≤ 1) (hx : 0 ≤ X) :
    deriv (trace D s) X = velocity s X * deriv D (path s X) := by
  have hm := on_layer hs (k:=⌊X⌋₊) ⟨Nat.floor_le hx,(Nat.lt_floor_add_one X).le⟩
  exact ((ha _ (layer_slit _ hm)).differentiableAt.hasDerivAt.scomp X (speed s X)).deriv

theorem smooth (ha : AnalyticOnNhd ℂ D slit) (hs : |s| ≤ 1) :
    ContinuousOn (trace D s) (Ici 0) ∧ ContinuousOn (deriv (trace D s)) (Ici 0) := by
  have hg : MapsTo (path s) (Ici 0) slit := fun x hx =>
    layer_slit _ (on_layer hs (k:=⌊x⌋₊) ⟨Nat.floor_le hx,(Nat.lt_floor_add_one x).le⟩)
  have hc : Continuous (path s) := continuous_iff_continuousAt.mpr fun x => (speed s x).continuousAt
  have hv : Continuous (velocity s) := by unfold velocity level;fun_prop
  refine ⟨ha.continuousOn.comp hc.continuousOn hg,?_⟩
  exact (hv.continuousOn.mul (ha.deriv.continuousOn.comp hc.continuousOn hg)).congr
    (fun _ hx => differentiate ha hs hx)

theorem speed_control (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hs : |s| ≤ 1) (hx : X ∈ Icc (k:ℝ) (k+1)) :
    ‖deriv (trace D s) X‖ ≤ 16*scale D (k+1) := by
  have hm := on_layer hs hx
  have hy : level X ≤ 2*level (k+1:ℕ) := by
    rw [Nat.cast_succ,← level_step];exact level_anti hx.1
  rw [differentiate ha hs ((Nat.cast_nonneg _).trans hx.1),norm_mul]
  have hw := (velocity_bound hs X).trans
    (show 2*level X ≤ 16*width (k+1) by unfold width;linarith)
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (speed_bound ha hi hm) (by norm_num)

theorem gap_control (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hs : |s| ≤ 1) (hx : X ∈ Icc (k:ℝ) (k+1)) :
    ‖trace D s X - trace D 0 X‖ ≤ scale D (k+1) := by
  rw [← dist_eq_norm]
  exact diameter_bound ha hi (on_layer hs hx) (on_layer (by norm_num) hx)

end LeanLibrary.StandardTraceSpeeds
