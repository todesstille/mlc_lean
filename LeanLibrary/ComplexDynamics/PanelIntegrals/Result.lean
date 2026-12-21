module

public import LeanLibrary.ComplexDynamics.PanelIntegrals.Split

/-! PanelIntegrals — Result. -/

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

def lane (N : ℕ) (S D : ℂ → ℂ) (v : ℂ) (k : ℕ) (b : Bool) :=
  part S D v (axial N k b) (track k b) (1+(if b then -sign k else sign k) • I)
    (level k) (2*level k)

def pair (N : ℕ) (S D : ℂ → ℂ) (v : ℂ) (k : ℕ) :=
  lane N S D v k false - lane N S D v k true

theorem one (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hu : ∀ x, HasDerivAt γ u x) (hγ : track k b₀ = γ)
    (hn : 2 ≤ N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) code (S ∘ PanelSupply.read) K r s t)
    (hr : ∀ w ∈ layer k, dist (D w) v ≤ R) :
    ‖part S D v (axial N k b₀) γ u (level k) (2*level k)‖ ≤ block N (r b₀) k * R := by
  subst γ
  refine pieces ha hf hu hn hc (level_pos _).le (by linarith [level_pos k])
    (power_at k N) (power_top k N) le_rfl ?_
  exact fun x hx => ⟨layer_slit _ (track_layer _ hx),hr _ (track_layer _ hx)⟩

theorem layer_bound (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hn : 2 ≤ N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) code (S ∘ PanelSupply.read) K r s t)
    (hr : ∀ w ∈ layer k, dist (D w) v ≤ R) :
    ‖pair N S D v k‖ ≤ (block N (r false) k + block N (r true) k)*R := by
  simp only [pair,lane,left_path,right_path,Bool.false_eq_true,ite_true,ite_false]
  rw [add_mul]
  exact (norm_sub_le ..).trans (add_le_add
    (one ha hf (side_speed _ _) (left_path k) hn hc hr)
    (one ha hf (side_speed _ _) (right_path k) hn hc hr))

def charge (N : ℕ) (S D : ℂ → ℂ) (v : ℂ) (k : ℕ) :=
  pair N S D v k + if k = 0 then stationary N S D v else 0

theorem charge_bound (ha : AnalyticOnNhd ℂ D slit) (hf : ContinuousOn S panel)
    (hn : 2 ≤ N)
    (hc : PhysicalSideBounds.Bounds (shoulderLevel N) code (S ∘ PanelSupply.read) K r s t)
    (hr : ∀ w ∈ layer k, dist (D w) v ≤ R) :
    ‖charge N S D v k‖ ≤ lengths N r s t k * R := by
  rw [charge,lengths,add_mul]
  refine (norm_add_le ..).trans (add_le_add (layer_bound ha hf hn hc hr) ?_)
  by_cases hk : k = 0
  · subst k
    simp only [PhysicalSquareSum.first,ite_true]
    exact three ha hf hn hc hr
  · simp [PhysicalSquareSum.first,hk]

end LeanLibrary.PanelIntegrals
