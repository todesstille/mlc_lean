module

public import LeanLibrary.ComplexDynamics.InletReversal.Solve

/-! InletReversal — Lift. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletReversal

open Complex Function Set Filter Metric Topology
open LeanLibrary.MarkedStrip LeanLibrary.NearParabolicFamily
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

open LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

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

open LeanLibrary.InletHeightGap

open LeanLibrary.DoublePassageDelay

open LeanLibrary.SymmetricDrift LeanLibrary.RotatedPolygon LeanLibrary.FullTurnShadow
variable {v : ℂ}

def outgoingPoint (n : ℕ) (Y G : ℂ → ℂ → ℂ) (a y : ℂ) :=
  row n Y (phaseOf a) (ReturningHalfPlane.sheet (launch G a y))

theorem lifted (g : Frame n l m M C δ Y G v h ρ K D R) (b : Start B K D ρ N)
    (he : e = 1 ∨ e = -1) (hk : N ≤ k) (hs : s ∈ disc D)
    (ht : late B D k) (hd : 9*loss K+2 ≤ D/(8*K)/8)
    (hr : Transports n D Y G e k r' K) :
    ∃ f, Reverse (mapTime G e k s) D s (D/(8*K)) (9*loss K+2) f ∧
      ∀ y ∈ closedBall ((D:ℂ)+s) (D/(8*K)/8),
        let a := detune e k s
        (launch G a y).re < 0 ∧
        (quadraticMap (plane n (phaseOf a)))^[r'] (inletPoint n Y G a (f y)) =
          outgoingPoint n Y G a y := by
  obtain ⟨f,hf⟩ := solve g b he hk hs ht hd
  refine ⟨f,hf,?_⟩
  intro y hy a
  obtain ⟨hw,hm⟩ := hf.solves _ hy
  rw [show 2*(D/(8*K)) = D/(4*K) by ring] at hw
  have hh := (g.ports.markings g.data g.fits).base _ (b.offset he hk hs)
  have heq : launch G a y = endpointMark G e k s (f y) := by
    conv => lhs;rw [← hm]
    change transit (base G a) (transit (base G a) (criticalValue*_)) / criticalValue = _
    rw [transit_involution hh,mul_div_cancel_left₀ _ cv_ne]
  rw [outgoingPoint,heq]
  exact ⟨(aim g b he hk hs hw).1,hr _ hs _ hw⟩

end LeanLibrary.InletReversal
