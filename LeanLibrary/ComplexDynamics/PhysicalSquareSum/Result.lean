module

public import LeanLibrary.ComplexDynamics.PhysicalSquareSum.Blocks

/-! PhysicalSquareSum — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhysicalSquareSum

open Function Set Filter Topology
open LeanLibrary.PhysicalSideBounds LeanLibrary.PeriodTiles
variable {N k n m : ℕ} {a b v : ℕ → ℝ} {C : ℝ}

variable {η t : ℝ} {S T : ℂ → ℂ} {W : Set ℂ} {r : Bool → ℕ → ℝ} {s : Bool → ℝ}

def lengths (N : ℕ) (r : Bool → ℕ → ℝ) (s : Bool → ℝ) (t : ℝ) (k : ℕ) :=
  block N (r false) k + block N (r true) k + first (s false+s true+t) k

theorem lengths_nonneg (h : Bounds η T S W r s t) (N k : ℕ) : 0 ≤ lengths N r s t k := by
  have hh (b) := block_nonneg (a := r b) (fun i => (h.long b i).1) N k
  refine add_nonneg (add_nonneg (hh _) (hh _)) ?_
  unfold first
  split
  · exact add_nonneg (add_nonneg (h.short false).1 (h.short true).1) h.upper.1
  · exact le_rfl

theorem three (x y z : ℝ) : (x+y+z)^2 ≤ 3*(x^2+y^2+z^2) := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

def constant : ℝ := 33*PhysicalSideBounds.constant

theorem lengths_sq (h : Bounds η T S W r s t) (hn : 1 ≤ N) :
    Summable (fun k => lengths N r s t k ^ 2) ∧
    ∑' k, lengths N r s t k ^ 2 ≤ constant*N*area W := by
  let C := PhysicalSideBounds.constant*area W
  have hc : 0 ≤ C := mul_nonneg PhysicalSideBounds.constant_pos.le (area_nonneg W)
  have he : C ≤ N*C := le_mul_of_one_le_left hc (by exact_mod_cast hn)
  have hh (b) := grouped N (h.summable b) (h.squares b)
  have ht : (s false+s true+t)^2 ≤ 9*C := (three ..).trans (by
    unfold C;linarith [h.short_sq false,h.short_sq true,h.upper_sq])
  obtain ⟨hs,hf⟩ := first_square (s false+s true+t)
  refine total (fun _ => sq_nonneg _) (fun k => ?_)
  have hf' := (hs.sum_le_tsum (Finset.range k) (fun _ _ => sq_nonneg _)).trans (hf.trans ht)
  have hg (b) : ∑ i ∈ Finset.range k, block N (r b) i ^ 2 ≤ N*C :=
    ((hh b).1.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (hh b).2
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ =>
    three (block N (r false) i) (block N (r true) i) (first (s false+s true+t) i))).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib]
  rw [show constant*N*area W = 33*(N*C) by unfold constant C;ring]
  linarith [hg false,hg true]

end LeanLibrary.PhysicalSquareSum
