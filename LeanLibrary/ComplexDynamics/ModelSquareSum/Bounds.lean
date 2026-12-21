module

public import LeanLibrary.ComplexDynamics.ModelSquareSum.Shape

/-! ModelSquareSum — Bounds. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.ModelSquareSum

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

open LeanLibrary.ModelLayers LeanLibrary.SchlichtDiskBounds LeanLibrary.LayerDistortion
open LeanLibrary.PeriodTiles
variable {x y w : ℂ}

theorem span (hw : w ∈ layer k) :
    dist (center k) w ≤ 2^7*(width k/2) := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [sub_re,sub_im,center_re,center_im,width]
  obtain ⟨hl,hu,hi,hj,hk⟩ := hw
  have hp := level_pos k
  have he : |1/2-w.im| ≤ 8*level k := by
    rcases hk with h|h
    · subst k
      have hh : level 0 = 1/16 := by simp [level]
      rw [Nat.cast_zero] at *
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_sub_comm]
      linarith
  have ht : |3*level k/2-w.re| ≤ level k := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem ordered (hk : k < m) : 2*level m ≤ level k := by
  have hl := level_anti (show ((k:ℝ)+1) ≤ m by exact_mod_cast hk)
  exact (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans_eq (level_step k).symm

theorem separated : Pairwise fun k m => Disjoint (ball (center k) (width k))
    (ball (center m) (width m)) := by
  intro k m hkm
  rw [disjoint_left]
  intro w hk hm
  obtain ⟨_,hk,hk'⟩ := within hk
  obtain ⟨_,hm,hm'⟩ := within hm
  rcases hkm.lt_or_gt with he|he
  · linarith [ordered he]
  · linarith [ordered he]

theorem disks (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (k : ℕ) (w : ℂ) (hw : w ∈ layer k) :
    Disk D w (width k) :=
  ⟨width_pos k,ha.mono (buffer hw),hi.mono (buffer hw)⟩

def osc (D : ℂ → ℂ) (k : ℕ) := diam (D '' layer k)

theorem control (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit) (k : ℕ) :
    Bornology.IsBounded (D '' layer k) ∧
    osc D k ^ 2 ≤ LayerDistortion.cost 7 * area (patch D (center k) (width k)) :=
  diameter (convex k) (disks ha hi k) (center_mem k) fun _ => span

theorem bounds (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit) : Bounds D (osc D) :=
  fun k _ hx _ hy => dist_le_diam_of_mem (control ha hi k).1 (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy)

end LeanLibrary.ModelSquareSum
