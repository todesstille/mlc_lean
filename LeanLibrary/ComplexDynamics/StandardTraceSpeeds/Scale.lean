module

public import LeanLibrary.ComplexDynamics.DirichletLoss.Result

/-! Part II Lemma 5.2, simultaneous control of all layer speeds. -/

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

def scale (D : ℂ → ℂ) (k : ℕ) :=
  √(cost 7 * area (patch D (ModelSquareSum.center k) (width k)))

theorem nonneg (D : ℂ → ℂ) (k : ℕ) : 0 ≤ scale D k := Real.sqrt_nonneg _

theorem diameter_bound (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hx : x ∈ layer k) (hy : y ∈ layer k) : dist (D x) (D y) ≤ scale D k :=
  (bounds ha hi k _ hx _ hy).trans (Real.le_sqrt_of_sq_le (control ha hi k).2)

theorem speed_bound (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hx : x ∈ layer k) : width k * ‖deriv D x‖ ≤ scale D k := by
  let z := ModelSquareSum.center k
  have hw := width_pos k
  have hs : ‖deriv D x‖ ≤ factor 7 * ‖deriv D z‖ := by
    refine (chain (ModelSquareSum.convex k) (disks ha hi k) (center_mem k) hx (span hx)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  refine (mul_le_mul_of_nonneg_left hs hw.le).trans (Real.le_sqrt_of_sq_le ?_)
  rw [show width k * (factor 7 * ‖deriv D z‖) = factor 7 * (width k * ‖deriv D z‖) by ring,
    mul_pow,cost]
  exact (mul_le_mul_of_nonneg_left (patch_lower (disks ha hi k _ (center_mem k)))
    (sq_nonneg _)).trans_eq (by ring)

theorem squared (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hb : Bornology.IsBounded (D '' polygon)) :
    Summable (fun k => scale D k ^ 2) ∧
    ∑' k, scale D k ^ 2 ≤ LayerDistortion.cost 7 * area (D '' polygon) := by
  have hh (k : ℕ) := covered (disks ha hi k _ (center_mem k))
  have hs (k : ℕ) : ball (center k) (width k) ⊆ polygon := fun _ h => (within h).1
  refine LayerDistortion.squares hb (D := fun k => patch D (center k) (width k))
    ?_ (fun _ => measurableSet_ball) (fun k => (hh k).trans (image_mono (hs k)))
    (cost_pos _).le (fun k => (Real.sq_sqrt
      (mul_nonneg (cost_pos _).le (area_nonneg _))).le)
  intro k m hkm
  apply Disjoint.mono (hh k) (hh m)
  apply disjoint_image_image
  intro x hx y hy he
  exact disjoint_left.mp (separated hkm) hx (hi (in_slit (hs k hx)) (in_slit (hs m hy)) he ▸ hy)

end LeanLibrary.StandardTraceSpeeds
