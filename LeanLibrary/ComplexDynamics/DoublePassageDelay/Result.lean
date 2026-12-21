module

public import LeanLibrary.ComplexDynamics.DoublePassageDelay.Twice

/-! DoublePassageDelay — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.DoublePassageDelay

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

open LeanLibrary.InletHeightGap

variable {k₀ : ℕ → ℕ} {E S₀ : ℕ → ℂ}

/-- The intermediate range between the two full returns excludes
both finite escape and attraction of the terminal projection. -/
theorem between (b : TerminalHeightTransfer.Passage d k₀ l M C δ P Q E U)
    (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M)
    (hg : ∀ᶠ i in atTop, Strong (d i) l M (k₀ i) C δ (P i) (Q i) (E i) (U i))
    (ht : Tendsto (TerminalHeightTransfer.reads k₀ M E Q U S₀) atTop (𝓝 w))
    (hZ : Reference Qzero Z) (hl : ∀ j, ∀ᶠ i in atTop, low d k₀ M E S₀ j i)
    (hh : ∀ D : ℕ, ∃ᶠ i in atTop, 2^(D*(d i+1)) <
        2^((2*k₀ i)*(d i+1)) *
          parameterHeight (point (d i+1) (k₀ i) (E i) (TerminalHeightTransfer.center M (S₀ i)))) :
    survives Z w ∧ ¬attracted (place Z w) ∧
      HornReciprocal.time (MarkedProjection.mark (place Z w)) = w := by
  obtain ⟨hu,he⟩ := b.survivor hs ht hZ hl
  refine ⟨hu,?_,he⟩
  intro hx
  obtain ⟨D,hd⟩ := twice b hs hg ht hZ hx
  exact hh D (hd.mono (fun _ hi => hi.not_gt))

end LeanLibrary.DoublePassageDelay
