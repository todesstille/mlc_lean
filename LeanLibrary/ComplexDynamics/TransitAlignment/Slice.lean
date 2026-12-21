module

public import LeanLibrary.ComplexDynamics.TransitTranslation.Result

/-! Aligning all limit profiles and inverse histories. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitAlignment

open LeanLibrary.DeckTransit LeanLibrary.CriticalShot LeanLibrary.TransitBounds

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain

variable {z w a s v b t x y : ℂ} {D R ε ρ r : ℝ} {h : ℂ → ℂ}
variable {W : ℂ → ℂ} {n N : ℕ} {u : ℕ → ℂ} {k : ℤ}

open LeanLibrary.OrbitComparison LeanLibrary.CriticalTransit LeanLibrary.ParabolicInfinity
open LeanLibrary.MovingPhase LeanLibrary.TransitTranslation
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

variable {L M : Ultrafilter ℕ} {Y : ℕ → ℂ}

/-- Any remote enough slice can be prescribed by solving in a
disk whose radius is proportional to the time already removed. -/
theorem match_slice (hl : (L : Filter ℕ) ≤ atTop) :
    ∀ᶠ n : ℕ in atTop, ∀ w : ℂ, ‖w+n‖ ≤ (n:ℝ)/32 →
      ∃ z, ‖z‖ ≤ (n:ℝ)/4 ∧ raw L n z = w := by
  filter_upwards [flat hl (show 0 < (1:ℝ)/32 by norm_num) (by norm_num),
    eventually_gt_atTop 0] with n hn hn'
  intro w hw
  let f := fun z => w-(raw L n z-z)
  have hc : Small f 0 ((n:ℝ)/4) := by
    refine ⟨by positivity,?_,?_⟩
    · rw [show 2*((n:ℝ)/4) = n/2 by ring]
      exact fun _ hz => analyticAt_const.fun_sub
        ((raw_analytic hl (hn _ hz).1).fun_sub analyticAt_id)
    intro z hz
    rw [show 2*((n:ℝ)/4) = n/2 by ring] at hz
    rw [dist_zero_right,show f z = w+n - (raw L n z-(z-n)) by unfold f;abel]
    exact (norm_sub_le _ _).trans (by linarith [(hn z hz).2,Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨z,⟨hz,he⟩,_⟩ := hc.fixed
  unfold f at he
  exact ⟨z,mem_closedBall_zero_iff.mp hz,by linear_combination -he⟩

theorem inverse_unique (hx : 1 < ‖x-1‖) (hy : 1 < ‖y-1‖)
    (he : forward x = forward y) : x = y := by
  have hn := norm_pos_iff.mp (by linarith : 0 < ‖x-1‖)
  have hm := norm_pos_iff.mp (by linarith : 0 < ‖y-1‖)
  have hh : (x-y)*((x-1)*(y-1)-1) = 0 := by
    unfold forward at he
    field_simp at he
    linear_combination he
  rcases mul_eq_zero.mp hh with h|h
  · exact sub_eq_zero.mp h
  have hl := congrArg norm (sub_eq_zero.mp h)
  rw [norm_mul,norm_one] at hl
  nlinarith

end LeanLibrary.TransitAlignment
