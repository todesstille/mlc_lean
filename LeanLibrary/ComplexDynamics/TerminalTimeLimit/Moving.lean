module

public import LeanLibrary.ComplexDynamics.TerminalTimeLimit.Place

/-! TerminalTimeLimit — Moving. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalTimeLimit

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
variable {M : ℝ} {a : ℕ → ℂ}

open LeanLibrary.MovingFlightMarks LeanLibrary.TurnQuotient
open LeanLibrary.ParabolicInfinity
variable {K D ρ t ε : ℝ} {a₁ : ℂ} {X : ℂ → ℂ} {H : ℂ → ℝ → ℂ} {J : Set ℝ}

open LeanLibrary.HornAttraction LeanLibrary.ScaledHornProjection LeanLibrary.ParabolicReturn

open LeanLibrary.HornReciprocal LeanLibrary.SecondTransitChart LeanLibrary.ReturningHalfPlane
open LeanLibrary.FlightSelection LeanLibrary.OrbitClockIdentity LeanLibrary.PhysicalFlightMarks
variable {c W : ℂ} {v₁ v₂ : ℕ → ℂ}

theorem projected_limit (b : Run d p l C δ P Q) (hC : 0 < C)
    (ht : Tendsto (fun i => readout (Q i) (p i) (v₁ i)) atTop (𝓝 w))
    (hw : (time w).re < 0) : Tendsto v₁ atTop (𝓝 (time w)) := by
  have hn : limitCoeff*w ≠ 0 := by
    intro he
    simp [time,invertAt,he] at hw
  have hh := (((scale_limit b hC).mul ht).inv₀ hn).neg
  apply hh.congr'
  filter_upwards [b.data,b.member] with i hi hu using read_back hi hu (v₁ i)

/-- A limit for the scalar terminal clock fixes the entire physical
point in the incoming basin. Both the first period and the endpoint
mark are allowed to move. -/
theorem moving (b : Run d p l C δ P Q) (hC : 0 < C) (hZ : Reference Qzero Z)
    (ht : Tendsto (fun i => readout (Q i) (p i) (v₁ i)) atTop (𝓝 w))
    (hd : 0 < D) (hw : ‖w+D‖ ≤ D/2) :
    Tendsto (fun i => row (d i) (P i) (p i) (ReturningHalfPlane.sheet (v₁ i)))
      atTop (𝓝 (place Z w)) := by
  have hy := side (coefficient_disk b hC) hd hw
  have hh := (regular_sheet hy).continuousAt.tendsto.comp (projected_limit b hC ht hy)
  exact (b.points hZ (read_sheet hy).1).eval tendsto_id hh

end LeanLibrary.TerminalTimeLimit
