module

public import LeanLibrary.ComplexDynamics.InletHeightGap.Attraction

/-! InletHeightGap — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletHeightGap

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

open LeanLibrary.InletOrbitClock

open LeanLibrary.InletCalibration

variable {L : ℝ} {u₀ : ℂ → ℂ} {r' : ℕ}

/-- If the limiting projected point is attracted, the delay in
physical escape is at least (p−D)q, with D chosen before the sequence. -/
theorem wait (hx : attracted x) (A : ℝ) :
    ∃ D : ℕ, ∀ {d P₀ : ℕ → ℕ} {E W V₀ : ℕ → ℂ} {Z : ℂ → ℂ},
      Reference Qzero Z → Tendsto d atTop atTop → Tendsto P₀ atTop atTop →
      (∀ᶠ i in atTop, E i = 1 ∨ E i = -1) →
      (∀ᶠ i in atTop, ‖W i‖ ≤ A) →
      Tendsto V₀ atTop (𝓝 x) →
      ∀ᶠ i in atTop, 2^(P₀ i*(d i+1)) *
        potential (point (d i+1) (P₀ i) (E i) (W i)) (V₀ i) ≤ 2^(D*(d i+1)) := by
  obtain ⟨K,hK,hs⟩ := long_delay
  obtain ⟨M,hm,hz,ha⟩ := (hs.and ((approaches hx hK).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*A))))).exists
  refine ⟨M+2,?_⟩
  intro d P₀ E W V₀ Z hZ hd hp he hw hv
  have hw' : ∀ᶠ i in atTop, ‖W i‖ ≤ (M:ℝ)/4 :=
    hw.mono fun i hi => by linarith
  have hr : LavaursCapture.ready (-1) M x := fun j _ => hx.1 j
  have hc := LavaursCapture.iterates hd (limit_phase hp he hw') hv hr
  filter_upwards [hm hZ hd hp he hw' hc hz] with i hi
  rw [pass,← iterate_mul,← point_eq,quadratic_height] at hi
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(M*(d i+1)))
  rw [← mul_assoc,mul_comm ((2:ℝ)^(M*(d i+1))) _,
    ← pow_add (2:ℝ) (M*(d i+1)),show M*(d i+1)+(M+2)*(d i+1)=(2*M+2)*(d i+1) by ring]
  rw [mul_comm (d i+1) M] at hi
  simpa only [mul_assoc] using hi

end LeanLibrary.InletHeightGap
