module

public import LeanLibrary.ComplexDynamics.TerminalParameters.Result

/-! A harmonic correction for a complete turn in reciprocal coordinates. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SymmetricDrift

open Function Filter Set Metric Topology
open scoped BigOperators
variable {D K B : ℝ} {i j k : ℕ}

/-- Sample the same harmonic primitive on the way in and on the way out. -/
def harm (D : ℝ) (i : ℕ) := ∑ j ∈ Finset.range i, (D+(j:ℝ))⁻¹

def rem (D : ℝ) (i : ℕ) := (D+harm D i)/(D+(i:ℝ))^2

def charge (D : ℝ) (k i : ℕ) := (k:ℝ)⁻¹ + rem D i + rem D (k-1-i)

theorem harm_step (D : ℝ) (i : ℕ) :
    harm D (i+1) = harm D i + (D+(i:ℝ))⁻¹ := Finset.sum_range_succ _ _

@[simp] theorem harm_zero (D : ℝ) : harm D 0 = 0 := by simp [harm]

theorem harm_pos (hD : 1 ≤ D) (i : ℕ) : 0 ≤ harm D i := by
  have : 0 < D := by linarith
  unfold harm
  positivity

theorem harm_small (hD : 1 ≤ D) (i : ℕ) : D * harm D i ≤ i := by
  have : 0 < D := by linarith
  induction i with
  | zero => simp
  | succ i ih =>
    rw [harm_step,mul_add,← div_eq_mul_inv]
    push_cast
    exact add_le_add ih ((div_le_iff₀ (by positivity)).mpr (by simp))

theorem rem_pos (hD : 1 ≤ D) (i : ℕ) : 0 ≤ rem D i := by
  have : 0 < D := by linarith
  have := harm_pos hD i
  unfold rem
  positivity

theorem rem_total (hD : 1 ≤ D) (k : ℕ) :
    ∑ i ∈ Finset.range k, rem D i ≤ 4 := by
  have hd : 0 < D := by linarith
  let f (i : ℕ) := 2 * (D+1+harm D i)/(D+i)
  have he (i : ℕ) : rem D i ≤ f i - f (i+1) := by
    have hh := harm_pos hD i
    unfold f rem
    rw [harm_step]
    push_cast
    rw [show 2*(D+1+harm D i)/(D+(i:ℝ)) -
        2*(D+1+(harm D i + (D+(i:ℝ))⁻¹))/(D+(i+1)) =
        2*(D+harm D i)/((D+i)*(D+(i+1))) by field_simp;ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (D+harm D i)*((D+i)*(2*(D+i))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum (s := Finset.range k) (fun i _ => he i)).trans ?_
  rw [Finset.sum_range_sub']
  have hh := harm_pos hD k
  have h₀ : f 0 ≤ 4 := by
    simp only [f,harm_zero,Nat.cast_zero,add_zero]
    rw [div_le_iff₀ hd];linarith
  exact (sub_le_self _ (by unfold f;positivity)).trans h₀

end LeanLibrary.SymmetricDrift
