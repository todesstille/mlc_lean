module

public import LeanLibrary.ComplexDynamics.ModelLayers.Layers

/-! ModelLayers — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelLayers

open Complex Function Set Filter Metric Topology
open scoped ComplexConjugate
open LeanLibrary.CanonicalRays LeanLibrary.DynamicalRays LeanLibrary.ExternalSeries LeanLibrary.ExternalApproximants
open LeanLibrary.SignedPhaseGeometry LeanLibrary.OrientedRayDisk LeanLibrary.FirstPhaseGeometry
open LeanLibrary.BackwardTurns LeanLibrary.ZeroRayTurns LeanLibrary.ContinuousZeroTurns
open LeanLibrary.SheetRayFormula LeanLibrary.ExteriorSheets LeanLibrary.OppositeLanding
open LeanLibrary.QuadrantMotion LeanLibrary.BackwardProgress LeanLibrary.SchlichtTurn
variable {α : ℚ} {z c : ℂ} {P Q X Y d : ℝ} {M : ℂ} {V B : ℂ → ℂ}
variable {p n : ℕ} {i : Family c p M V (seriesAt c)}

open LeanLibrary.SheetTurns

open LeanLibrary.SquaringPolygon LeanLibrary.ExteriorPolygon
variable {k m l : ℕ} {s : ℝ} {D : ℂ → ℂ} {v : ℕ → ℝ}

def sum (v : ℕ → ℝ) (k m : ℕ) := ∑ r ∈ Finset.range m, v (k+r)

theorem through (h : Bounds D v) (hs : X ∈ Icc (start k) ((k+m:ℕ):ℝ)) :
    dist (D (axisPt X)) (D (axisPt (start k))) ≤ sum v k (m+1) := by
  induction m generalizing X with
  | zero =>
    simpa [sum] using h k _ (axis_layer hs) _ (axis_layer (left_mem_Icc.mpr (start_le k)))
  | succ m ih =>
    rw [sum,Finset.sum_range_succ]
    have hn := h.nonneg (k+(m+1))
    rcases le_total X ((k+m:ℕ):ℝ) with hl | hl
    · exact (ih ⟨hs.1,hl⟩).trans (le_add_of_nonneg_right hn)
    have hx : start k ≤ ((k+m:ℕ):ℝ) := (start_le k).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
    have hg : start (k+(m+1)) = ((k+m:ℕ):ℝ) := start_next (k+m)
    have hz : X ∈ Icc (start (k+(m+1))) ((k+(m+1):ℕ):ℝ) := ⟨hg.trans_le hl,hs.2⟩
    have hu := h (k+(m+1)) _ (axis_layer hz) _ (axis_layer
      (left_mem_Icc.mpr (start_le (k+(m+1)))))
    rw [hg] at hu
    exact (dist_triangle _ (D (axisPt ((k+m:ℕ):ℝ))) _).trans
      ((add_le_add hu (ih (right_mem_Icc.mpr hx))).trans_eq (add_comm ..))

theorem initial_le (h : Bounds D v) (k : ℕ) (hm : 0 < m) : v k ≤ sum v k m := by
  simpa only [add_zero,sum] using Finset.single_le_sum (f := fun r => v (k+r))
    (fun r _ => h.nonneg _) (Finset.mem_range.mpr hm)

theorem axis_window (h : Bounds D v) (k : ℕ)
    (hs : X ∈ Icc (start k) (start k+lengthFactor*P)) :
    dist (D (axisPt X)) (D (axisPt (start k))) ≤ sum v k (SheetTurns.length P) := by
  apply through (m := ⌈lengthFactor*P⌉₊+1) h
  refine ⟨hs.1,?_⟩
  push_cast
  linarith [hs.2,start_le k,Nat.le_ceil (lengthFactor*P)]

/-- The window lemma, including k = 0 and the closed ends of every
layer. One common length is used for the entire family. -/
theorem window (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : SheetTurns.threshold ≤ P) (hb : Formula α z i B)
    (hv : Bounds (branch i) v) (k : ℕ) {w : ℂ} (hw : w ∈ layer k) :
    dist (branch i w) (B 0) ≤ 34*sum v k (SheetTurns.length P) := by
  have ht := SheetTurns.window h hc hp hb (start_nonneg k) (fun _ hs => axis_window hv k hs)
  have he := hv k _ hw _ (axis_layer (left_mem_Icc.mpr (start_le k)))
  have hi := initial_le hv k (m := SheetTurns.length P) (by unfold SheetTurns.length;omega)
  rw [dist_comm] at ht
  exact (dist_triangle _ (branch i (axisPt (start k))) _).trans (by linarith)

end LeanLibrary.ModelLayers
