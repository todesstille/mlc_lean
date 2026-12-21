module

public import LeanLibrary.ComplexDynamics.InletOrbitClock.Inlet

/-! InletOrbitClock — Route. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletOrbitClock

open Complex Function Set Filter Metric Topology
open LeanLibrary.AttractingSector LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
open LeanLibrary.InouShishikuraDomain LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily
open LeanLibrary.CommonPetal LeanLibrary.LiftedHorn LeanLibrary.CriticalShot LeanLibrary.OuterBridge
open LeanLibrary.CriticalInverse LeanLibrary.AnalyticMotion LeanLibrary.HyperbolicComponents
open LeanLibrary.MovingFlight LeanLibrary.HolomorphicCollar
variable {f Z : ℂ → ℂ} {z w x u : ℂ} {r C δ : ℝ} {n l : ℕ} {Y G : ℂ → ℂ → ℂ}

open LeanLibrary.RootPetal

open LeanLibrary.RegularOrbit LeanLibrary.OrbitComparison LeanLibrary.PetalLimit
open LeanLibrary.QuadraticClock LeanLibrary.JointTransit LeanLibrary.IncomingBasin
variable {d : ℕ → ℕ} {p : ℕ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {U V : ℕ → ℂ → ℂ} {m : ℕ}

open LeanLibrary.PetalReading

open LeanLibrary.TransitGreen LeanLibrary.HornContinuation
open LeanLibrary.MarkedProjection
variable {M : ℕ} {a : ℕ → ℂ} {B R h : ℝ} {e s : ℂ} {j i k N η : ℕ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

open LeanLibrary.TerminalTimeLimit

open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.SuccessiveCharts LeanLibrary.ParameterHeight LeanLibrary.SatelliteReadback
open LeanLibrary.SecondPhysicalWindow LeanLibrary.SatelliteResidue LeanLibrary.TransitWindow

open LeanLibrary.TerminalHeightTransfer

open LeanLibrary.ForwardSatelliteTime LeanLibrary.FullTurnLift
open LeanLibrary.RepellingFatou LeanLibrary.ReciprocalFlight LeanLibrary.InfinityJet
variable {y : ℂ} {S T : Set ℂ}

open LeanLibrary.LavaursFibers

open LeanLibrary.QuantitativeInverse
variable {r₀ r₁ : ℝ} {a₀ b₀ : ℂ → ℂ}
variable (g : Marks K D ρ J r₀ r₁ (base G) X H) (b : Start B K D ρ N)
  (he : e = 1 ∨ e = -1) (hk : N ≤ k)

def route (G : ℂ → ℂ → ℂ) (i : ℕ) (a w : ℂ) :=
  (twist (base G a) (turn a))^[i] (ParabolicInfinity.transit (base G a) w)

theorem physical (G : ℂ → ℂ → ℂ) (i : ℕ) (a w : ℂ) :
    route G i a w = criticalValue * (horn G (phaseOf a))^[i] (launch G a w) := by
  induction i with
  | zero => exact (mul_div_cancel₀ _ cv_ne).symm
  | succ i ih =>
    rw [route,iterate_succ_apply',← route,ih,transition,iterate_succ_apply']

include g b he hk
theorem travel (hs : s ∈ disc D) (hw : w ∈ inlet K D) :
    let a := detune e k s
    (∀ i ≤ k, ‖route G i a w‖ < QuantitativeInverse.radius) ∧
    0 < (route G k a w).re := by
  intro a
  have hf := g.base _ (b.offset he hk hs)
  have hx : 4*K * ‖ParabolicInfinity.transit (base G a)
      (ParabolicInfinity.transit (base G a) w) - D‖ ≤ D := by
    rw [transit_involution hf]
    exact (inside b hw).1
  have htt := (b.time k hk).window b.level he (disc_iff.mp hs)
  exact ⟨fun i hi => ((ReciprocalFlight.flight b.level htt hf hx).1 i hi).2,
    ReturningHalfPlane.terminal b.level (b.time k hk) he hs hf hx⟩

theorem analytic_route {p : ℂ} (ha : AnalyticAt ℂ a₀ p) (h₁ : a₀ p = detune e k s)
    (hb : AnalyticAt ℂ b₀ p) (hs : s ∈ disc D) (hw : b₀ p ∈ inlet K D) :
    ∀ i ≤ k, AnalyticAt ℂ (fun z => route G i (a₀ z) (b₀ z)) p := by
  have hu : a₀ p ∈ ball (0:ℂ) ρ := h₁ ▸ b.offset he hk hs
  have hx := travel g b he hk hs hw
  rw [← h₁] at hx
  intro i hi
  induction i with
  | zero =>
    have hr : AnalyticAt ℂ (uncurry (base G ∘ a₀)) (p,0) :=
      by
        have hprod : AnalyticAt ℂ (fun z : ℂ × ℂ => (a₀ z.1,z.2)) (p,0) :=
          (ha.comp (f := Prod.fst) analyticAt_fst).prod analyticAt_snd
        exact (g.regular (a₀ p,(0:ℂ)) ⟨hu,mem_ball_self
          (by norm_num [QuantitativeInverse.radius])⟩).comp (f := fun z : ℂ × ℂ => (a₀ z.1,z.2)) (x := (p,0)) hprod
    have hf : ∀ᶠ z in 𝓝 p, (base G ∘ a₀) z ∈ baseClass := by
      filter_upwards [ha.continuousAt.eventually (isOpen_ball.mem_nhds hu)] with z hz
      exact g.base _ hz
    exact MovingFlightMarks.reciprocal hr hf hb (inside b hw).2.2
  | succ i ih =>
    have ht := ((turn_jet.1 _ trivial).comp ha).mul (ih (by omega))
    have hh : turn (a₀ p)*route G i (a₀ p) (b₀ p) ∈ ball (0:ℂ) (2*QuantitativeInverse.radius) := by
      rw [mem_ball_zero_iff,norm_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (g.rotates _ hu) (norm_nonneg _))
        (mul_lt_mul_of_pos_left (hx.1 i (by omega)) (by norm_num))
    have hg := (g.regular _ (show (a₀ p,turn (a₀ p)*route G i (a₀ p) (b₀ p)) ∈ _ from
      ⟨hu,hh⟩)).comp (f := fun z => (a₀ z,turn (a₀ z)*route G i (a₀ z) (b₀ z))) (ha.prod ht)
    apply hg.congr
    filter_upwards with z
    simp [route,twist,iterate_succ_apply']

end LeanLibrary.InletOrbitClock
