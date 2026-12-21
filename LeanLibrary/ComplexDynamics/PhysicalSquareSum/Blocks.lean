module

public import LeanLibrary.ComplexDynamics.PhysicalSideBounds.Result

/-! Consecutive blocks of N pieces give a linear loss N in the squared bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSquareSum

open Function Set Filter Topology
open LeanLibrary.PhysicalSideBounds LeanLibrary.PeriodTiles
variable {N k n m : ℕ} {a b v : ℕ → ℝ} {C : ℝ}

/-- k = 0 is the top group. Each following group contains N consecutive
dyadic pieces on each of the inner sides. -/
def block (N : ℕ) (a : ℕ → ℝ) (k : ℕ) := ∑ j ∈ Finset.range N, a (k*N+j)

theorem block_nonneg (h : ∀ i, 0 ≤ a i) (N k : ℕ) : 0 ≤ block N a k :=
  Finset.sum_nonneg fun _ _ => h _

theorem block_sq (N k : ℕ) (a : ℕ → ℝ) :
    block N a k ^ 2 ≤ N * block N (fun i => a i^2) k := by
  simpa [block] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1:ℝ))
    (fun j => a (k*N+j))

theorem join (N k : ℕ) (a : ℕ → ℝ) :
    ∑ i ∈ Finset.range k, block N a i = ∑ i ∈ Finset.range (k*N), a i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,Nat.succ_mul,Finset.sum_range_add]
    rfl

theorem total {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k)
    (h : ∀ k, ∑ i ∈ Finset.range k, f i ≤ C) :
    Summable f ∧ ∑' i, f i ≤ C := by
  have hs := summable_of_sum_range_le hf h
  exact ⟨hs,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩

theorem grouped (N : ℕ) (hs : Summable (fun i => a i ^ 2)) (ha : ∑' i, a i^2 ≤ C) :
    Summable (fun k => block N a k ^ 2) ∧
    ∑' k, block N a k ^ 2 ≤ N*C := by
  refine total (fun _ => sq_nonneg _) (fun k => ?_)
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ => block_sq N i a)).trans ?_
  rw [← Finset.mul_sum,join]
  exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans ha)
    (Nat.cast_nonneg _)

def first (x : ℝ) (k : ℕ) := if k = 0 then x else 0

theorem first_square (x : ℝ) :
    Summable (fun i => first x i ^ 2) ∧ ∑' i, first x i ^ 2 ≤ x^2 := by
  apply total (fun _ => sq_nonneg _)
  intro k
  cases k with
  | zero => simp [sq_nonneg]
  | succ k => simp [first,ite_pow]

end LeanLibrary.PhysicalSquareSum
