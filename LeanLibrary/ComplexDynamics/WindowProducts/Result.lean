module

public import LeanLibrary.ComplexDynamics.WindowProducts.Cauchy

/-! WindowProducts — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowProducts

open Function Set Filter Topology
open LeanLibrary.PhysicalSideBounds LeanLibrary.PeriodTiles
variable {N k n m : ℕ} {a b v : ℕ → ℝ} {C : ℝ}

open LeanLibrary.PhysicalSquareSum

variable {D P Q : ℝ}

open Complex LeanLibrary.SheetTurns LeanLibrary.ModelSquareSum LeanLibrary.LayerDistortion
open LeanLibrary.SignedPhaseGeometry LeanLibrary.SheetRayFormula LeanLibrary.OrientedRayDisk
open LeanLibrary.CanonicalRays LeanLibrary.ExteriorSheets
variable {η t : ℝ} {S T : ℂ → ℂ} {W : Set ℂ} {r : Bool → ℕ → ℝ} {s : Bool → ℝ}
variable {α : ℚ} {z c M : ℂ} {p : ℕ} {V B : ℂ → ℂ} {i : Family c p M V (seriesAt c)}

def factor := 34*(lengthFactor+3)*√(PhysicalSquareSum.constant * LayerDistortion.cost 7)

theorem factor_pos : 0 < factor := by
  have hh : 0 < PhysicalSquareSum.constant :=
    mul_pos (by norm_num) PhysicalSideBounds.constant_pos
  have hh' := LayerDistortion.cost_pos 7
  have ht := length_pos
  unfold factor;positivity

theorem normalize (hp : 1 ≤ P) (N : ℕ) {U V : ℝ} :
    34 * (SheetTurns.length P * √((PhysicalSquareSum.constant*N*U)*(LayerDistortion.cost 7*V))) ≤
      factor * (√(N:ℝ)*P) * √(U*V) := by
  have hc : 0 ≤ PhysicalSquareSum.constant :=
    (mul_pos (by norm_num) PhysicalSideBounds.constant_pos).le
  have hd := (LayerDistortion.cost_pos 7).le
  rw [show PhysicalSquareSum.constant*N*U*(LayerDistortion.cost 7*V) =
    (PhysicalSquareSum.constant*LayerDistortion.cost 7)*((N:ℝ)*(U*V)) by ring,
    Real.sqrt_mul (mul_nonneg hc hd),Real.sqrt_mul (Nat.cast_nonneg N)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (length_le hp) (by positivity)) (by norm_num)) ?_
  unfold factor
  exact le_of_eq (by ring)

def product (N : ℕ) (P : ℝ) (r : Bool → ℕ → ℝ) (s : Bool → ℝ) (t : ℝ)
    (D : ℂ → ℂ) (k : ℕ) :=
  lengths N r s t k * ModelLayers.sum (osc D) k (SheetTurns.length P)

theorem estimate (h : Geometry (beta α z) (face α c) P Q)
    (hc : c ∈ mandelbrotSet) (hp : SheetTurns.threshold ≤ P) (hp' : 1 ≤ P)
    (hb : Formula α z i B) (hd : Bounds η T S W r s t) (hn : 1 ≤ N) :
    Summable (product N P r s t (branch i)) ∧
    34 * (∑' k, product N P r s t (branch i) k) ≤ factor * (√(N:ℝ)*P) * √(area W * area (domain i)) := by
  obtain ⟨ha,ha'⟩ := lengths_sq hd hn
  obtain ⟨hv,hv',_⟩ := ModelSquareSum.estimate h hc hp hb
  obtain ⟨hh,hg⟩ := series ha ha' hv hv' (lengths_nonneg hd N) (fun _ => Metric.diam_nonneg)
    (SheetTurns.length P)
  exact ⟨hh,(mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 34)).trans
    (normalize hp' N)⟩

end LeanLibrary.WindowProducts
