module

public import LeanLibrary.ComplexDynamics.FlightVariation.Increment

/-! FlightVariation — Bound. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightVariation

open Complex Function Set Filter Metric Topology
open LeanLibrary.RealPassage

variable {i j k n m : ℕ} {c w d z : ℂ} {B R ε : ℝ}

theorem sum_steps {f : ℕ → ℂ} {a : ℂ} {D : ℝ} (hk : k ≤ j)
    (hh : ∀ i, k ≤ i → i < j →
      ‖f (i+1)-f i-((weight n (i+1):ℂ)-weight n i)*a‖ ≤ D*drift n i) :
    ‖f j-f k-((weight n j:ℂ)-weight n k)*a‖ ≤ D*(flight n j-flight n k) := by
  induction j, hk using Nat.le_induction with
  | base => simp
  | succ j hk ih =>
    have he := ih (fun i hi hi' => hh i hi (by omega))
    rw [show f (j+1)-f k-((weight n (j+1):ℂ)-weight n k)*a =
      (f j-f k-((weight n j:ℂ)-weight n k)*a) +
      (f (j+1)-f j-((weight n (j+1):ℂ)-weight n j)*a) by ring,flight_step]
    exact (norm_add_le _ _).trans ((add_le_add he
      (hh j hk (Nat.lt_succ_self _))).trans (by ring_nf;exact le_rfl))

theorem sum_bound {f : ℕ → ℂ} {a : ℂ} {D : ℝ} (hn : 0 < n) (hk : k ≤ j) (hj : j ≤ n+1)
    (hh : ∀ i, k ≤ i → i < j →
      ‖f (i+1)-f i-((weight n (i+1):ℂ)-weight n i)*a‖ ≤ D*drift n i) :
    ‖f j‖ ≤ ‖f k‖+2*‖a‖+D*(flight n j-flight n k) := by
  have he := sum_steps hk hh
  have hg := norm_le_norm_sub_add (f j - f k) (((weight n j:ℂ)-weight n k)*a)
  rw [norm_mul] at hg
  linarith [norm_le_norm_sub_add (f j) (f k),
    mul_le_mul_of_nonneg_right (weight_diff hn hk hj) (norm_nonneg a)]

/-- On a segment of small real displacement the variation is uniformly
bounded. In the first order formula the error is quadratic in the bound
and linear in the real displacement. -/
theorem controlled (hn : 0 < n) (hk : k ≤ j) (hj : j ≤ n+1) (hx : -(1:ℝ)/4 ≤ flight n k)
    (hR : 1 ≤ R) (hd : 16*R*(flight n j-flight n k) ≤ 1)
    (h₁ : ‖driver n c‖ ≤ R/8) (h₂ : ‖change n c w k‖ ≤ R/8) :
    ‖change n c w j‖ ≤ R ∧
    ‖change n c w j - change n c w k - ((weight n j:ℂ)-weight n k)*driver n c‖ ≤
      4*R^2*(flight n j-flight n k) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh (i : ℕ) (hi : k ≤ i) (hi' : i < j) :=
      one_step hn (hx.trans (flight_mono n hi)) hR
        (ih i hi' hi (by omega) (by
          refine le_trans ?_ hd
          gcongr; exact flight_mono n hi'.le)).1
    refine ⟨(sum_bound hn hk hj hh).trans ?_,sum_steps hk hh⟩
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ R by linarith)]

end LeanLibrary.FlightVariation
