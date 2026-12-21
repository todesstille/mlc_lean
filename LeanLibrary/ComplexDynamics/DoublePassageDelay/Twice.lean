module

public import LeanLibrary.ComplexDynamics.DoublePassageDelay.Charts

/-! DoublePassageDelay — Twice. -/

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

/-- For an attracted terminal limit the parameter orbit pays the
second-period cost twice. The constant may depend on the limiting
point, and there is no comparison hypothesis between the periods. -/
theorem twice (b : TerminalHeightTransfer.Passage d k₀ l M C δ P Q E U)
    (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M)
    (hg : ∀ᶠ i in atTop, Strong (d i) l M (k₀ i) C δ (P i) (Q i) (E i) (U i))
    (ht : Tendsto (TerminalHeightTransfer.reads k₀ M E Q U S₀) atTop (𝓝 w))
    (hZ : Reference Qzero Z) (hx : attracted (place Z w)) :
    ∃ D : ℕ, ∀ᶠ i in atTop, 2^((2*k₀ i)*(d i+1)) *
        parameterHeight (point (d i+1) (k₀ i) (E i) (TerminalHeightTransfer.center M (S₀ i))) ≤
          2^(D*(d i+1)) := by
  let V₀ := fun i => terminal (d i) (k₀ i) M (P i) (E i) (U i) (S₀ i)
  have hh := b.bound hs ht
  rw [← ofReal_natCast] at hh
  have hv : Tendsto V₀ atTop (𝓝 (place Z w)) :=
    TerminalTimeLimit.moving (v₁ := fun i => U i (S₀ i)) (b.run hs) b.pos hZ ht
      (Nat.cast_pos.mpr b.depth) hh
  obtain ⟨D,hd⟩ := InletHeightGap.wait hx ((M:ℝ)/4)
  have hu : ∀ᶠ i in atTop, ‖TerminalHeightTransfer.center M (S₀ i)‖ ≤ (M:ℝ)/4 :=
    hs.mono fun i hi => by simpa [TerminalHeightTransfer.center] using disc_iff.mp hi
  refine ⟨M+2+D,?_⟩
  filter_upwards [hg,hs,hd hZ b.large b.long (b.patch.mono (fun _ h => h.sign)) hu hv]
    with i hi hs' he
  let c := point (d i+1) (k₀ i) (E i) (TerminalHeightTransfer.center M (S₀ i))
  have hl : 2^(k₀ i*(d i+1)) * parameterHeight c ≤ 2^((M+2)*(d i+1)) * potential c (V₀ i) :=
    hi.lower _ hs'
  rw [two_mul,Nat.add_mul,Nat.add_mul (M+2) D,pow_add,mul_assoc,pow_add (2:ℝ) ((M+2)*(d i+1))]
  apply (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (2:ℝ)^(k₀ i*(d i+1)))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end LeanLibrary.DoublePassageDelay
