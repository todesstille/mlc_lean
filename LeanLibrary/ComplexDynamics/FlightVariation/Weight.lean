module

public import LeanLibrary.ComplexDynamics.FlightVariation.Step

/-! FlightVariation — Weight. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightVariation

open Complex Function Set Filter Metric Topology
open LeanLibrary.RealPassage

variable {i j k n m : ℕ} {c w d z : ℂ} {B R ε : ℝ}

def driver (n : ℕ) (c : ℂ) := (n:ℂ)^3 * (c - reference n)

def weight (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => weight n k + 1/((n:ℝ)^3 * drift n (k+1))

theorem weight_mono (hn : 0 < n) : Monotone (weight n) := by
  apply monotone_nat_of_le_succ
  intro k
  have hp := pos hn (k+1)
  rw [weight]
  exact le_add_of_nonneg_right (by positivity)

theorem weight_bound (hn : 0 < n) (k : ℕ) : weight n k ≤ (k:ℝ)/n := by
  have hs : (0:ℝ) < n := by exact_mod_cast hn
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [weight,Nat.cast_succ,add_div]
    refine add_le_add ih (one_div_le_one_div_of_le hs ?_)
    have hh : (1:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
    calc
      (n:ℝ) ≤ n * Real.pi^2 := by simpa using mul_le_mul_of_nonneg_left hh hs.le
      _ = (n:ℝ)^3 * (speed n)^2 := by unfold speed;field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

theorem weight_diff (hn : 0 < n) (hk : k ≤ j) (hj : j ≤ n+1) :
    ‖((weight n j:ℂ) - weight n k)‖ ≤ 2 := by
  have h₀ : 0 ≤ weight n k := weight_mono hn (Nat.zero_le k)
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (weight_mono hn hk))]
  have hh : (j:ℝ) ≤ 2*n := by exact_mod_cast (show j ≤ 2*n by omega)
  linarith [(weight_bound hn j).trans ((div_le_iff₀ (by positivity)).mpr hh)]

theorem force (hn : 0 < n) (c : ℂ) (k : ℕ) :
    ((weight n (k+1):ℂ)-weight n k)*driver n c =
      (c-reference n)/(drift n (k+1):ℂ) := by
  have hp : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [weight,driver]
  push_cast
  ring_nf
  simp [hp]

end LeanLibrary.FlightVariation
