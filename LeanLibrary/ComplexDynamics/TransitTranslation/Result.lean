module

public import LeanLibrary.ComplexDynamics.TransitTranslation.Rigid

/-! TransitTranslation — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TransitTranslation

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
open LeanLibrary.AnalyticMotion LeanLibrary.PhaseAccuracy LeanLibrary.QuadraticShot

variable {J m : ℕ} {T : ℝ}

variable {L : Ultrafilter ℕ}

theorem evolution (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) :
    ∀ᶠ n : ℕ in atTop, raw L n x = forward (raw L (n+1) x) ∧
      (n:ℝ)/2 ≤ ‖raw L (n+1) x - 1‖ := by
  filter_upwards [recurrence hl x,(tendsto_add_atTop_nat 1).eventually (growth hl x)]
    with n hn hm
  have hh := hm.2
  rw [Nat.cast_add,Nat.cast_one] at hh
  exact ⟨hn,by linarith⟩

theorem descend (hl : (L : Filter ℕ) ≤ atTop) {m n : ℕ} (hm : m ≤ n)
    (he : clock L (n+1) (x+1) = clock L n x) :
    clock L (m+1) (x+1) = clock L m x := by
  induction n, hm using Nat.le_induction with
  | base => exact he
  | succ n _ ih =>
    apply ih
    rw [clock_step hl (x+1) (n+1),clock_step hl x n,he]

/-- Every limiting transit profile intertwines unit translation with
Qzero. In particular its speed is fixed with no scale ambiguity. -/
theorem translate (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) (m : ℕ) :
    clock L (m+1) (x+1) = clock L m x := by
  have ht := ((difference hl (x+1) x).comp (tendsto_add_atTop_nat 1)).sub (advance hl x)
  rw [add_sub_cancel_left,sub_self] at ht
  have hh : Tendsto (fun n => raw L (n+1) (x+1) - raw L n x) atTop (𝓝 0) := by
    refine ht.congr (fun n => ?_)
    simp only [comp_apply]
    abel
  have hs : ∀ᶠ n : ℕ in atTop, raw L (n+1) (x+1) = raw L n x := by
    apply rigid _ (evolution hl x) hh
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (evolution hl (x+1))] with n hn
    have hu := hn.2
    rw [Nat.cast_add,Nat.cast_one] at hu
    exact ⟨hn.1,by linarith⟩
  obtain ⟨n,he,hn⟩ := (hs.and (eventually_ge_atTop m)).exists
  apply descend hl hn
  rw [raw,raw,reciprocal,reciprocal,neg_inj,inv_inj,
    mul_right_inj' (coeff_ne (show Qzero ∈ baseClass from Or.inl rfl))] at he
  exact he

theorem functional (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) (n : ℕ) :
    clock L n (x+1) = Qzero (clock L n x) := by
  rw [clock_step hl (x+1) n,translate hl]

theorem same_profile (hl : (L : Filter ℕ) ≤ atTop) (x : ℂ) (n : ℕ) :
    clock L n x = clock L 0 (x-n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hh := translate hl (x-1) n
    rw [Nat.cast_succ]
    rw [sub_add_cancel,ih,show x-1-(n:ℂ) = x-(n+1) by ring] at hh
    exact hh

end LeanLibrary.TransitTranslation
