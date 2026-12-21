module

public import LeanLibrary.ComplexDynamics.FlightVariation.Bound

/-! FlightVariation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.FlightVariation

open Complex Function Set Filter Metric Topology
open LeanLibrary.RealPassage

variable {i j k n m : ℕ} {c w d z : ℂ} {B R ε : ℝ}

/-- The same real reference path can compare two simultaneous moving
parameters. Only the difference of the drivers enters the stability bound. -/
theorem stability (hn : 0 < n) (hk : k ≤ j) (hj : j ≤ n+1) (hx : -(1:ℝ)/4 ≤ flight n k)
    (hR : 1 ≤ R) (hd : 16*R*(flight n j-flight n k) ≤ 1)
    (hc : ∀ i, k ≤ i → i ≤ j → ‖change n c w i‖ ≤ R)
    (hv : ∀ i, k ≤ i → i ≤ j → ‖change n d z i‖ ≤ R) :
    ‖change n c w j - change n d z j‖ ≤
      2*(‖change n c w k - change n d z k‖+2*‖driver n c-driver n d‖) := by
  let f := fun i => change n c w i-change n d z i
  let a := driver n c-driver n d
  let A := ‖f k‖+2*‖a‖
  have ha : 0 ≤ A := by unfold A;positivity
  have hf (r : ℕ) (hr : k ≤ r) (hr' : r ≤ j) : ‖f r‖ ≤ 2*A := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hh (i : ℕ) (hi : k ≤ i) (hi' : i < r) :
          ‖f (i+1)-f i-((weight n (i+1):ℂ)-weight n i)*a‖ ≤ (12*R*A)*drift n i := by
        have hg := hi'.le.trans hr'
        have hu := difference_step hn (hx.trans (flight_mono n hi)) hR (hc i hi hg) (hv i hi hg)
        have hp := pos hn i
        refine hu.trans ((mul_le_mul_of_nonneg_left (ih i hi' hi hg)
          (show 0 ≤ 6*R*drift n i by exact mul_nonneg (by linarith) hp.le)).trans ?_)
        ring_nf
        exact le_rfl
      refine (sum_bound hn hr (hr'.trans hj) hh).trans ?_
      change A+_ ≤ 2*A
      have hh' : 16*R*(flight n r-flight n k) ≤ 1 := by
        refine le_trans ?_ hd
        gcongr; exact flight_mono n hr'
      nlinarith [mul_le_mul_of_nonneg_right hh' ha]
  exact hf j hk le_rfl

end LeanLibrary.FlightVariation
