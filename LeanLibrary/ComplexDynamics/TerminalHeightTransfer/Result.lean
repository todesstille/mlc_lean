module

public import LeanLibrary.ComplexDynamics.TerminalHeightTransfer.Passage

/-! TerminalHeightTransfer — Result. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.TerminalHeightTransfer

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

variable {k₀ : ℕ → ℕ} {E S₀ : ℕ → ℂ}

def reads (k₀ : ℕ → ℕ) (M : ℕ) (E : ℕ → ℂ) (Q : ℕ → ℂ → ℂ → ℂ)
    (U : ℕ → ℂ → ℂ) (S₀ : ℕ → ℂ) (i : ℕ) :=
  readout (Q i) (phases k₀ M E S₀ i) (U i (S₀ i))

def low (d k₀ : ℕ → ℕ) (M : ℕ) (E S₀ : ℕ → ℂ) (j i : ℕ) :=
  2^((k₀ i+j)*(d i+1)) *
    parameterHeight (point (d i+1) (k₀ i) (E i) (center M (S₀ i))) ≤ 1

theorem Passage.bound (b : Passage d k₀ l M C δ P Q E U)
    (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M) (ht : Tendsto (reads k₀ M E Q U S₀) atTop (𝓝 w)) :
    ‖w+(M:ℂ)‖ ≤ (M:ℝ)/2 := by
  refine le_of_tendsto ((ht.add_const (M:ℂ)).norm) ?_
  filter_upwards [b.patch,hs] with i hi hu using hi.range_bound hu

theorem Passage.test (b : Passage d k₀ l M C δ P Q E U)
    (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M) (ht : Tendsto (reads k₀ M E Q U S₀) atTop (𝓝 w))
    (hZ : Reference Qzero Z) (hl : ∀ᶠ i in atTop, low d k₀ M E S₀ (j+1) i) :
    place Z w ∉ escaping (-1) j := by
  have hh := b.bound hs ht
  rw [← ofReal_natCast] at hh
  refine finite_test (v₁ := fun i => U i (S₀ i)) (b.run hs) b.pos hZ ht
    (Nat.cast_pos.mpr b.depth) hh ?_
  filter_upwards [b.patch,hs,hl] with i hi hu hv using (hi.bound _ hu _).trans hv

theorem Passage.survivor (b : Passage d k₀ l M C δ P Q E U)
    (hs : ∀ᶠ i in atTop, S₀ i ∈ disc M) (ht : Tendsto (reads k₀ M E Q U S₀) atTop (𝓝 w))
    (hZ : Reference Qzero Z) (hl : ∀ j : ℕ, ∀ᶠ i in atTop, low d k₀ M E S₀ j i) :
    survives Z w ∧ HornReciprocal.time (MarkedProjection.mark (place Z w)) = w := by
  have hh := b.bound hs ht
  rw [← ofReal_natCast] at hh
  have hw := side (coefficient_disk (b.run hs) b.pos) (Nat.cast_pos.mpr b.depth) hh
  have he := identifies_place hZ hw
  exact ⟨⟨he.1,fun j => b.test hs ht hZ (hl (j+1))⟩,he.2⟩

end LeanLibrary.TerminalHeightTransfer
