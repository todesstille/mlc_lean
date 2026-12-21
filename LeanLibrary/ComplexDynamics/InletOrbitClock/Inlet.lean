module

public import LeanLibrary.ComplexDynamics.InletOrbitClock.Rigidity

/-! InletOrbitClock — Inlet. -/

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

/-- Reciprocal input disk, independent of the detuning. -/
def inlet (K D : ℝ) := closedBall (D:ℂ) (D/(4*K))

theorem inside (b : Start B K D ρ N) (hw : w ∈ inlet K D) :
    4*K * ‖w-D‖ ≤ D ∧ ‖w-D‖ ≤ D/2 ∧ w ≠ 0 := by
  have hk := b.level.toBounds.large
  rw [inlet,mem_closedBall,dist_eq_norm,le_div_iff₀ (by linarith : 0 < 4*K)] at hw
  have hl : ‖w-D‖ ≤ D/2 := by nlinarith [norm_nonneg (w-(D:ℂ))]
  refine ⟨by linarith,hl,?_⟩
  rintro rfl
  rw [zero_sub,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by linarith [b.large])] at hl
  linarith [b.large]

def incomingLog (z : ℂ) := ReturningHalfPlane.sheet (-z)+1/2

theorem incomingLog_spec (hx : 0 < x.re) :
    AnalyticAt ℂ incomingLog x ∧ 1 < (incomingLog x).re ∧
    (incomingLog x).re < 3 ∧ turn (incomingLog x) = x := by
  have hl : (-x).re < 0 := by simpa
  obtain ⟨h₁,h₂,h₃⟩ := read_sheet hl
  refine ⟨((regular_sheet hl).comp (f := fun z => -z) analyticAt_id.neg).add analyticAt_const,
    ?_,?_,?_⟩
  · rw [incomingLog,add_re];norm_num;linarith
  · rw [incomingLog,add_re];norm_num;linarith
  rw [incomingLog,add_turn,h₃,turn,show kappa*(1/2) = Real.pi*I by unfold kappa;ring,
    Complex.exp_pi_mul_I];ring

/-- Turn the reciprocal input into an actual horn mark. -/
def launch (G : ℂ → ℂ → ℂ) (a w : ℂ) := ParabolicInfinity.transit (base G a) w / criticalValue

theorem launch_spec (b : Start B K D ρ N) (hw : w ∈ inlet K D) (hf : base G a₁ ∈ baseClass) :
    0 < (launch G a₁ w).re ∧ readout G (phaseOf a₁) (launch G a₁ w) = w := by
  have hh : ParabolicInfinity.transit (base G a₁) (-ParabolicInfinity.transit (base G a₁) w) = -w := by
    rw [show ParabolicInfinity.transit (base G a₁) (-ParabolicInfinity.transit (base G a₁) w) =
        -(ParabolicInfinity.transit (base G a₁) (ParabolicInfinity.transit (base G a₁) w)) by
      simp only [ParabolicInfinity.transit,invertAt,mul_neg,inv_neg,neg_neg],transit_involution hf]
  have hp := ReturningHalfPlane.right (y := -ParabolicInfinity.transit (base G a₁) w) hf
    (show 1 ≤ D by linarith [b.large])
    (by rw [hh,neg_add_eq_sub,norm_sub_rev];exact (inside b hw).2.1)
  have he : criticalValue*launch G a₁ w = ParabolicInfinity.transit (base G a₁) w := mul_div_cancel₀ _ cv_ne
  refine ⟨?_,?_⟩
  · rw [← he,neg_re,mul_re] at hp
    norm_num [criticalValue] at hp
    linarith
  rw [readout,he]
  exact transit_involution hf w

end LeanLibrary.InletOrbitClock
