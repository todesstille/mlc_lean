module

public import LeanLibrary.ComplexDynamics.TerminalTimeLimit.Moving

/-! TerminalTimeLimit — Result. -/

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

open LeanLibrary.TransitWindow

/-- A terminal time survives if no finite Lavaurs passage from the
corresponding physical section reaches the escaping set. -/
def survives (Z : ℂ → ℂ) (w : ℂ) :=
  place Z w ∈ basin ∧ ∀ j : ℕ, place Z w ∉ escaping (-1) j

theorem finite_test {j : ℕ} (b : Run d p l C δ P Q)
    (hC : 0 < C) (hZ : Reference Qzero Z)
    (ht : Tendsto (fun i => readout (Q i) (p i) (v₁ i)) atTop (𝓝 w))
    (hd : 0 < D) (hw : ‖w+D‖ ≤ D/2)
    (hh : ∀ᶠ i in atTop, height (d i) (p i) (j+1)
      (row (d i) (P i) (p i) (ReturningHalfPlane.sheet (v₁ i))) ≤ 1) :
    place Z w ∉ escaping (-1) j := by
  rintro ⟨hr,he⟩
  have hc := height_limit b.large b.central (moving b hC hZ ht hd hw) hr
  have hg := gap b.large (Nat.lt_succ_self j) hc he
  obtain ⟨i,hi,hu⟩ := (hh.and (hg.eventually (eventually_gt_atTop 1))).exists
  exact hi.not_gt hu

theorem all_tests (b : Run d p l C δ P Q) (hC : 0 < C) (hZ : Reference Qzero Z)
    (ht : Tendsto (fun i => readout (Q i) (p i) (v₁ i)) atTop (𝓝 w))
    (hd : 0 < D) (hw : ‖w+D‖ ≤ D/2)
    (hh : ∀ j : ℕ, ∀ᶠ i in atTop, height (d i) (p i) j
      (row (d i) (P i) (p i) (ReturningHalfPlane.sheet (v₁ i))) ≤ 1) :
    survives Z w :=
  ⟨(identifies_place hZ (side (coefficient_disk b hC) hd hw)).1,
    fun j => finite_test b hC hZ ht hd hw (hh (j+1))⟩

end LeanLibrary.TerminalTimeLimit
