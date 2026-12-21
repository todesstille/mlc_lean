module

public import LeanLibrary.ComplexDynamics.PhaseWindow.Retreat

/-! PhaseWindow — Branch. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.PhaseWindow

open Complex Function Set Filter Metric Topology
open LeanLibrary.NearParabolicFamily LeanLibrary.LogarithmicRotation
open LeanLibrary.CylinderProjection LeanLibrary.LiftIncrement
open LeanLibrary.CylinderLift LeanLibrary.PoleAvoidance LeanLibrary.LiftBounds
open LeanLibrary.QuantitativeInverse LeanLibrary.FixedPointSplitting
open LeanLibrary.SeamTime LeanLibrary.LiftSeam LeanLibrary.LiftDrift LeanLibrary.AbelSeam
open LeanLibrary.InouShishikura
open LeanLibrary.ParabolicInfinity
open LeanLibrary.PhysicalFlight LeanLibrary.AnalyticMotion
open LeanLibrary.MovingDiagram LeanLibrary.PerturbedAtlas
open LeanLibrary.EndMultiplier LeanLibrary.NormalizedTransit
open LeanLibrary.OrbitComparison LeanLibrary.RegularOrbit LeanLibrary.MarkedStrip
open LeanLibrary.CriticalTransit LeanLibrary.TiltedFatou LeanLibrary.AttractingSector
open LeanLibrary.EndDisplacement LeanLibrary.EndSlope
open LeanLibrary.ParabolicReturn LeanLibrary.ReturnOrder LeanLibrary.CylinderChart
open LeanLibrary.ModelCollar LeanLibrary.CylinderEnd LeanLibrary.CubicLog
open LeanLibrary.AlignedReturn LeanLibrary.SheetVertex LeanLibrary.SecondMultiplier
open LeanLibrary.BridgeMotion LeanLibrary.HighTransit LeanLibrary.DeckTransit
open LeanLibrary.LiftPassage LeanLibrary.InouShishikuraDomain


open LeanLibrary.CriticalShot LeanLibrary.MovingPhase LeanLibrary.LiftedFamily
open LeanLibrary.HyperbolicComponents LeanLibrary.Tuning
open LeanLibrary.TrappedReturn LeanLibrary.ExteriorLogarithm LeanLibrary.CardioidPortrait
open LeanLibrary.RepellingDomain LeanLibrary.RepellingWedge LeanLibrary.SheetEscape
open LeanLibrary.QuadraticShot
open scoped ComplexConjugate

variable {f h W : ℂ → ℂ} {a z w t u v x y : ℂ} {n N J m : ℕ} {D R ρ r s T ε : ℝ}

variable {S K : Set ℂ} {g : ℂ → ℂ}

def Stays (n : ℕ) (p : ℂ × ℂ) := ∀ j ≤ n, chain j p ∈ X

theorem stays_near (hu : u ∈ X) (n : ℕ) :
    ∀ᶠ p in 𝓝 (u, (0:ℂ)), Stays n p := by
  induction n with
  | zero =>
    filter_upwards [continuousAt_fst.eventually (open_X.eventually_mem hu)] with p hp
    intro j hj
    rw [show j = 0 by omega]
    exact hp
  | succ n ih =>
    have hx : chain (n+1) (u,0) ∈ X := by
      rw [initial_chain];exact stepQ_maps.iterate _ hu
    filter_upwards [ih,(analytic_chain hu (n+1)).continuousAt.eventually (open_X.eventually_mem hx)]
      with p hp hp'
    intro j hj
    rcases hj.eq_or_lt with rfl|hl
    · exact hp'
    · exact hp j (by omega)

theorem Stays.lower {p : ℂ × ℂ} (h : Stays (n+1) p) : Stays n p :=
  fun i hi => h i (by omega)

theorem Stays.hits (h : Stays n (u,a)) :
    (twist Qzero (turn a))^[n] (chain n (u,a) ^ 2) = u^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show chain (n+1) (u,a) = retreat a (chain n (u,a)) from iterate_succ_apply' ..,
      iterate_succ_apply,retreat_step a (h n (by omega))]
    exact ih h.lower

theorem chain_inj (h₁ : Stays n (u,a)) (h₂ : Stays n (v,a))
    (he : chain n (u,a) = chain n (v,a)) : u = v := by
  induction n with
  | zero => exact he
  | succ n ih =>
    rw [show chain (n+1) (u,a) = retreat a (chain n (u,a)) from iterate_succ_apply' ..,
      show chain (n+1) (v,a) = retreat a (chain n (v,a)) from iterate_succ_apply' ..,
      retreat,retreat] at he
    exact ih h₁.lower h₂.lower
      (stepQ_injective (h₁ n (by omega)) (h₂ n (by omega))
        (mul_left_cancel₀ (Complex.exp_ne_zero _) he))

theorem square_inj (hn : 0 < n) (h₁ : Stays n (u,a)) (h₂ : Stays n (v,a))
    (he : chain n (u,a)^2 = chain n (v,a)^2) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · exact chain_inj h₁ h₂ he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show chain (k+1) (u,a) = retreat a (chain k (u,a)) from iterate_succ_apply' ..,
    show chain (k+1) (v,a) = retreat a (chain k (v,a)) from iterate_succ_apply' ..,
    retreat,retreat,← mul_neg] at he
  have hh := congrArg Complex.re (mul_left_cancel₀ (Complex.exp_ne_zero _) he)
  rw [neg_re] at hh
  linarith [stepQ_pos (h₁ k (by omega)),stepQ_pos (h₂ k (by omega))]

end LeanLibrary.PhaseWindow
