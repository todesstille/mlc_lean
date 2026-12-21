module

public import LeanLibrary.ComplexDynamics.HornCovering.Result
public import LeanLibrary.ComplexDynamics.CollarExtension.Slope

@[expose] public section
noncomputable section

namespace LeanLibrary.EscapePaths
open Complex Function Set Filter Metric Topology

/-! Bounds on first differing coefficients of lifted motions force transversality. -/

variable {k : ℕ} {a b d : ℕ → ℂ} {c : ℂ} {w : ℕ → ℕ → ℂ}

/-- Defect from the linearized orbit, summed over successive pullbacks.
The two endpoint coefficients are the only errors that survive the summation. -/
theorem sum_defect (hd : d 0 = 1) (hr : ∀ i < k, d (i+1) = a i * d i + b i)
    (hw : ∀ n i, i < k → w n (i+1) = a i * w (n+1) i + b i * w n 0)
    (hb : ∀ i < k, ∃ M : ℝ, ∀ n, ‖w n i‖ ≤ M) :
    ∀ i ≤ k, ∃ C : ℝ, ∀ N : ℕ,
      ‖(∑ n ∈ Finset.range N, w n i) - d i * ∑ n ∈ Finset.range N, w n 0‖ ≤ C := by
  intro i hi
  induction i with
  | zero => exact ⟨0,fun _ => by simp [hd]⟩
  | succ i ih =>
    obtain ⟨C,hC⟩ := ih (by omega)
    obtain ⟨M,hM⟩ := hb i hi
    refine ⟨‖a i‖ * (C + (M + M)),fun N => ?_⟩
    let S (j : ℕ) := ∑ n ∈ Finset.range N, w n j
    have H : S (i+1) = a i * (S i + (w N i - w 0 i)) + b i * S 0 := by
      rw [← Finset.sum_range_sub (fun n => w n i) N]
      unfold S
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by rw [hw n i hi]; ring
    change ‖S (i+1) - d (i+1) * S 0‖ ≤ _
    rw [H,hr i hi, show a i * (S i + (w N i - w 0 i)) + b i * S 0 -
        (a i * d i + b i) * S 0 = a i * ((S i - d i * S 0) + (w N i - w 0 i)) by ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hC N)
      ((norm_sub_le _ _).trans (add_le_add (hM N) (hM 0))))) (norm_nonneg _)

/-- A fixed nonzero last coefficient would accumulate linearly if the endpoint
derivative vanished. No subsequence or choice of an invariant jet is needed. -/
theorem endpoint_ne_zero (hd : d 0 = 1) (hr : ∀ i < k, d (i+1) = a i * d i + b i)
    (hw : ∀ n i, i < k → w n (i+1) = a i * w (n+1) i + b i * w n 0)
    (hb : ∀ i < k, ∃ M : ℝ, ∀ n, ‖w n i‖ ≤ M)
    (he : ∀ n, w n k = c) (hc : c ≠ 0) : d k ≠ 0 := by
  obtain ⟨C,hC⟩ := sum_defect hd hr hw hb k le_rfl
  obtain ⟨N,hN⟩ := exists_nat_gt (C / ‖c‖)
  intro hz
  have H := hC N
  simp [hz,he,nsmul_eq_mul] at H
  exact (not_lt.mpr H) ((div_lt_iff₀ (norm_pos_iff.mpr hc)).mp hN)

end LeanLibrary.EscapePaths
