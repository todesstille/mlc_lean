module

public import LeanLibrary.ComplexDynamics.TransitAlignment.History

/-! TransitAlignment — Result. -/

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

variable {L M : Ultrafilter ℕ}

theorem anchor (hl : (L : Filter ℕ) ≤ atTop) (hm : (M : Filter ℕ) ≤ atTop) :
    ∃! z, ∀ᶠ n : ℕ in atTop, raw L n z = raw M n 0 := by
  apply align (Y := fun n => raw M n 0) hl
  filter_upwards [uniform_step hm,flat hm (show 0 < (1:ℝ)/32 by norm_num) (by norm_num)]
    with n hn hb
  obtain ⟨h₁,h₂⟩ := hn 0 (by rw [norm_zero];positivity)
  refine ⟨h₁,h₂,?_⟩
  have hh := (hb 0 (mem_closedBall_self (by positivity))).2
  rw [zero_sub,sub_neg_eq_add] at hh
  linarith

theorem transport (hl : (L : Filter ℕ) ≤ atTop) (hm : (M : Filter ℕ) ≤ atTop)
    (hz : ∀ᶠ n : ℕ in atTop, raw L n z = raw M n 0) (x : ℂ) (m : ℕ) :
    clock L m (x+z) = clock M m x := by
  have ht := (difference hl (x+z) z).sub (difference hm x 0)
  rw [add_sub_cancel_right,sub_zero,sub_self] at ht
  have hh : Tendsto (fun n => raw L n (x+z) - raw M n x) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [hz] with n hn
    rw [hn]; abel
  obtain ⟨n,he,hn⟩ := ((rigid (evolution hl (x+z)) (evolution hm x) hh).and
    (eventually_ge_atTop m)).exists
  rw [raw,raw,reciprocal,reciprocal,neg_inj,inv_inj,
    mul_right_inj' (coeff_ne (show Qzero ∈ baseClass from Or.inl rfl))] at he
  induction n, hn using Nat.le_induction with
  | base => exact he
  | succ n _ ih =>
    apply ih
    rw [clock_step hl (x+z) n,clock_step hm x n,he]

/-- Every pair of limits differs by a unique change of phase origin. -/
theorem unique_translation (hl : (L : Filter ℕ) ≤ atTop) (hm : (M : Filter ℕ) ≤ atTop) :
    ∃! z, ∀ x : ℂ, clock L 0 (x+z) = clock M 0 x := by
  obtain ⟨z,hz,hu⟩ := anchor hl hm
  refine ⟨z,fun x => transport hl hm hz x 0,?_⟩
  intro w hw
  apply hu
  refine Eventually.of_forall fun n => ?_
  unfold raw
  rw [same_profile hl,same_profile hm,show w-(n:ℂ) = 0-n+w by abel,hw]

theorem aperiodic (hl : (L : Filter ℕ) ≤ atTop)
    (hz : ∀ x : ℂ, clock L 0 (x+z) = clock L 0 x) : z = 0 :=
  (unique_translation hl hl).unique hz (by simp)

end LeanLibrary.TransitAlignment
