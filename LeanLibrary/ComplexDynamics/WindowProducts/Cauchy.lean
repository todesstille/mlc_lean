module

public import LeanLibrary.ComplexDynamics.PhysicalSquareSum.Result

/-! Sliding-window Cauchy bounds and the exact square-root weight of one cell. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.WindowProducts

open Function Set Filter Topology
open LeanLibrary.PhysicalSideBounds LeanLibrary.PeriodTiles
variable {N k n m : ℕ} {a b v : ℕ → ℝ} {C : ℝ}

open LeanLibrary.PhysicalSquareSum

variable {D P Q : ℝ}

theorem shifted (hv : Summable (fun k => v k^2)) (hd : ∑' k, v k^2 ≤ D) (n r : ℕ) :
    ∑ k ∈ Finset.range n, v (k+r)^2 ≤ D := by
  have he := (hv.sum_le_tsum (Finset.range (r+n)) (fun _ _ => sq_nonneg _)).trans hd
  rw [Finset.sum_range_add] at he
  have hh : 0 ≤ ∑ k ∈ Finset.range r, v k^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  simpa only [add_comm r] using (le_trans (le_add_of_nonneg_left hh) he)

theorem bound (ha : Summable (fun k => a k^2)) (hc : ∑' k, a k^2 ≤ C)
    (hv : Summable (fun k => v k^2)) (hd : ∑' k, v k^2 ≤ D) (n m : ℕ) :
    ∑ k ∈ Finset.range n, a k * ModelLayers.sum v k m ≤ m * √(C*D) := by
  have hc' : 0 ≤ C := (tsum_nonneg (fun _ => sq_nonneg _)).trans hc
  have he := (ha.sum_le_tsum (Finset.range n) (fun _ _ => sq_nonneg _)).trans hc
  simp only [ModelLayers.sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ ∈ Finset.range m, √(C*D) := by
      refine Finset.sum_le_sum fun r _ =>
        (Real.sum_mul_le_sqrt_mul_sqrt _ a (fun k => v (k+r))).trans ?_
      rw [Real.sqrt_mul hc']
      exact mul_le_mul (Real.sqrt_le_sqrt he) (Real.sqrt_le_sqrt (shifted hv hd n r))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by simp

theorem series (ha : Summable (fun k => a k^2)) (hc : ∑' k, a k^2 ≤ C)
    (hv : Summable (fun k => v k^2)) (hd : ∑' k, v k^2 ≤ D)
    (ha' : ∀ i, 0 ≤ a i) (hv' : ∀ i, 0 ≤ v i) (m : ℕ) :
    Summable (fun k => a k * ModelLayers.sum v k m) ∧
    ∑' k, a k * ModelLayers.sum v k m ≤ m * √(C*D) :=
  total (fun _ => mul_nonneg (ha' _) (Finset.sum_nonneg fun _ _ => hv' _))
    (fun n => bound ha hc hv hd n m)

end LeanLibrary.WindowProducts
