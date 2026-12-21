module

public import LeanLibrary.ComplexDynamics.DyadicContours.Layers

/-! DyadicContours — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DyadicContours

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

theorem left_path (k : ℕ) : track k false = bottom (sign k) (origin k) := by
  funext x
  exact loc_eq _ _

theorem right_path (k : ℕ) : track k true = bottom (-(sign k)) (1-origin k) := by
  funext x
  exact (loc_eq _ _).trans (TrapezoidGreen.reverse (sign k) (origin k) x)

def turn (F D : ℂ → ℂ) (v : ℂ) (k : ℕ) :=
  slopes F D v (sign k) (origin k) (level k) (2*level k)

theorem one (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hu : ∀ x, HasDerivAt γ u x) (hγ : track k b₀ = γ)
    (hn : 2 ≤ N) (hm : Mark T N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ D) K r s t)
    (hr : ∀ w ∈ layer k, dist (D w) v ≤ R) :
    ‖segment F D v γ u (level k) (2*level k)‖ ≤ block N (r b₀) k * R := by
  subst γ
  refine pieces ha hf hu hn hc (level_pos _).le (by linarith [level_pos k])
    (power_at k N) (power_top k N) (fun i hi x hx => track_mark hm hi b₀ hx) ?_
  exact fun x hx => ⟨layer_slit _ (track_layer _ hx),hr _ (track_layer _ hx)⟩

theorem layer_bound (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hn : 2 ≤ N) (hm : Mark T N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ D) K r s t)
    (hr : ∀ w ∈ layer k, dist (D w) v ≤ R) :
    ‖turn F D v k‖ ≤ (block N (r false) k + block N (r true) k)*R := by
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (one ha hf (side_speed _ _) (left_path k) hn hm hc hr)
    (one ha hf (side_speed _ _) (right_path k) hn hm hc hr))

def row (F D : ℂ → ℂ) (v : ℂ) (k : ℕ) :=
  turn F D v k + if k = 0 then fixed F D v else 0

theorem row_bound (ha : AnalyticOnNhd ℂ D slit) (hf : Continuous F)
    (hn : 2 ≤ N) (hm : Mark T N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) T (F ∘ D) K r s t)
    (hr : ∀ w ∈ layer k, dist (D w) v ≤ R) :
    ‖row F D v k‖ ≤ lengths N r s t k * R := by
  rw [row,lengths,add_mul]
  refine (norm_add_le ..).trans (add_le_add (layer_bound ha hf hn hm hc hr) ?_)
  by_cases hk : k = 0
  · subst k
    simp only [PhysicalSquareSum.first,ite_true]
    exact three ha hf hn hm hc hr
  · simp [PhysicalSquareSum.first,hk]

end LeanLibrary.DyadicContours
