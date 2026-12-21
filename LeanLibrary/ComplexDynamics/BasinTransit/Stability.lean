module

public import LeanLibrary.ComplexDynamics.FlightTransport.Result

/-! Propagation through the end of the critical passage. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.BasinTransit

open Complex Function Set Filter Metric Topology
open LeanLibrary.LogarithmicRotation LeanLibrary.CriticalShot LeanLibrary.TransitBounds
open LeanLibrary.NearParabolicFamily LeanLibrary.InouShishikuraDomain
open LeanLibrary.TransitTranslation LeanLibrary.HyperbolicComponents
open LeanLibrary.MirrorLine LeanLibrary.LiftedFamily LeanLibrary.RealPassage
open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.QuadraticShot LeanLibrary.PhaseAccuracy LeanLibrary.AnalyticMotion

variable {a z : ℂ} {n m : ℕ} {L M : Ultrafilter ℕ}

open LeanLibrary.TransitOrigin LeanLibrary.ParameterHeight LeanLibrary.GreenContinuity
open LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights LeanLibrary.OuterBridge
open LeanLibrary.ExternalEscape LeanLibrary.DiskRadical
variable {c : ℂ} {B ε : ℝ} {K : Set ℂ}

open LeanLibrary.FlightVariation LeanLibrary.TransitGreen LeanLibrary.MeridianArc
variable {u v X : ℕ → ℂ} {w t s : ℂ} {R : ℝ} {k j : ℕ}

open LeanLibrary.FlightTransport
variable {d : ℂ} {J : ℕ}

theorem short_weight (hn : 0 < n) (hk : k ≤ j) :
    ‖(weight n j:ℂ)-weight n k‖ ≤ ((j:ℝ)-k)/n := by
  have hs : (0:ℝ) < n := by exact_mod_cast hn
  rw [← ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (weight_mono hn hk))]
  induction j, hk using Nat.le_induction with
  | base => simp
  | succ j hk ih =>
    rw [FlightVariation.weight,Nat.cast_succ,add_sub_right_comm,add_sub_right_comm (j:ℝ),add_div]
    refine add_le_add ih (one_div_le_one_div_of_le hs ?_)
    have hh : (1:ℝ) ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
    calc
      (n:ℝ) ≤ n * Real.pi^2 := by simpa using mul_le_mul_of_nonneg_left hh hs.le
      _ = (n:ℝ)^3 * (speed n)^2 := by unfold speed;field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- Keep the actual time fraction when comparing different parameters. -/
theorem short_stability (hn : 0 < n) (hk : k ≤ j) (hx : -(1:ℝ)/4 ≤ flight n k)
    (hR : 1 ≤ R) (hd : 16*R*(flight n j-flight n k) ≤ 1)
    (hc : ∀ i, k ≤ i → i ≤ j → ‖change n c w i‖ ≤ R)
    (hv : ∀ i, k ≤ i → i ≤ j → ‖change n d z i‖ ≤ R) :
    ‖change n c w j - change n d z j‖ ≤
      2*(‖change n c w k - change n d z k‖+((j:ℝ)-k)/n*‖driver n c-driver n d‖) := by
  let f := fun i => change n c w i-change n d z i
  let a := driver n c-driver n d
  let A := ‖f k‖+((j:ℝ)-k)/n*‖a‖
  have hkj : (k:ℝ) ≤ j := by exact_mod_cast hk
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
      have hx' := sum_steps hr hh
      have hy := norm_le_norm_sub_add (f r - f k) (((weight n r:ℂ)-weight n k)*a)
      rw [norm_mul] at hy
      have hu : ‖(weight n r:ℂ)-weight n k‖ ≤ ((j:ℝ)-k)/n :=
        (short_weight hn hr).trans (by gcongr)
      have ht : ‖f r‖ ≤ A+12*R*A*(flight n r-flight n k) := by
        unfold A at *
        linarith [norm_le_norm_sub_add (f r) (f k),
          mul_le_mul_of_nonneg_right hu (norm_nonneg a)]
      refine ht.trans ?_
      have hh' : 16*R*(flight n r-flight n k) ≤ 1 := by
        refine le_trans ?_ hd
        gcongr; exact flight_mono n hr'
      nlinarith [mul_le_mul_of_nonneg_right hh' ha]
  exact hf j hk le_rfl

end LeanLibrary.BasinTransit
