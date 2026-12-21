module

public import LeanLibrary.ComplexDynamics.ModelSquareSum.Bounds

/-! ModelSquareSum — Result. -/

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

theorem squared (ha : AnalyticOnNhd ℂ D slit) (hi : InjOn D slit)
    (hb : Bornology.IsBounded (D '' polygon)) :
    Summable (fun k => osc D k ^ 2) ∧
    ∑' k, osc D k ^ 2 ≤ LayerDistortion.cost 7 * area (D '' polygon) := by
  have hh (k : ℕ) := covered (disks ha hi k _ (center_mem k))
  have hs (k : ℕ) : ball (center k) (width k) ⊆ polygon := fun _ h => (within h).1
  refine LayerDistortion.squares hb (D := fun k => patch D (center k) (width k))
    ?_ (fun _ => measurableSet_ball) (fun k => (hh k).trans (image_mono (hs k)))
    (cost_pos _).le (fun k => (control ha hi k).2)
  intro k m hkm
  apply Disjoint.mono (hh k) (hh m)
  apply disjoint_image_image
  intro x hx y hy he
  exact disjoint_left.mp (separated hkm) hx (hi (in_slit (hs k hx)) (in_slit (hs m hy)) he ▸ hy)

theorem estimate (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : SheetTurns.threshold ≤ P) (hb : Formula α z i B) :
    Summable (fun k => osc (branch i) k ^ 2) ∧
    ∑' k, osc (branch i) k ^ 2 ≤ LayerDistortion.cost 7 * area (domain i) ∧
    Tendsto (osc (branch i)) atTop (𝓝 0) ∧
    ∀ k, ∀ w ∈ layer k, dist (branch i w) (B 0) ≤
      34 * ModelLayers.sum (osc (branch i)) k (SheetTurns.length P) := by
  have ha := (sheet i).analytic
  have hi := (sheet i).injective (slit_injective (chosen_chart hc))
  obtain ⟨hs,he⟩ := squared ha hi hb.bounded
  refine ⟨hs,he,?_,fun k w hw => ModelLayers.window h hc hp hb (bounds ha hi) k hw⟩
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hs.tendsto_atTop_zero
  rw [Real.sqrt_zero] at ht
  exact ht.congr' (Eventually.of_forall fun _ => Real.sqrt_sq diam_nonneg)

end LeanLibrary.ModelSquareSum
