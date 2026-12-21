module

public import LeanLibrary.ComplexDynamics.TerminalHeightTransfer.Power

/-! TerminalHeightTransfer — Patch. -/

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

variable {p₀ : ℕ} {u₀ : ℂ → ℂ}

def first (p₀ : ℕ) (e z : ℂ) := phaseOf (e/((p₀:ℂ)-z))
def center (M : ℕ) (s : ℂ) := s+2*M
def clockMap (M p₀ : ℕ) (e : ℂ) (G : ℂ → ℂ → ℂ) (u₀ : ℂ → ℂ) (s : ℂ) :=
  readout G (first p₀ e (center M s)) (u₀ s) + M

/-- All normalization and timing data used in the limit. The variable
s is centered at −2M and the physical reciprocal parameter is s+2M. -/
structure Patch (n l M p₀ : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ)
    (e : ℂ) (u₀ : ℂ → ℂ) : Prop where
  data : Data n l C δ Y G
  sign : e = 1 ∨ e = -1
  chart : Chart M (clockMap M p₀ e G u₀)
  member : ∀ s ∈ disc M, first p₀ e (center M s) ∈ ball (-1:ℂ) δ
  bound : ∀ s ∈ disc M, ∀ j : ℕ,
    let a := first p₀ e (center M s)
    height n a j (row n Y a (ReturningHalfPlane.sheet (u₀ s))) ≤
      2^((p₀+j)*(n+1)) * parameterHeight (point (n+1) p₀ e (center M s))

theorem first_shift : first (k+2*M) e (center M s) = phase e k s := by
  simp only [first,center,phase,comp_apply,detune]
  push_cast
  ring_nf

theorem point_eq : point (n+1) p₀ e z = plane n (first p₀ e z) := by
  conv => rhs; rw [LeanLibrary.PrimaryRayTails.translate]
  simp [point,first,phaseOf,add_comm]

theorem patch (g : Frame n l m M C δ Y G (label id 1 n) h ρ K M R)
    (b : Start B K M ρ N) (he : e = 1 ∨ e = -1) (hk : N ≤ k)
    (hM : 0 < M) (hn : 0 < n) (hi : InjOn (plane n) (ball (-1:ℂ) ρ))
    (hr : room n l N C R) :
    Patch n l M (k+2*M) C δ Y G e
      (lastMark G (PhysicalFlightMarks.input n m M C δ Y) e k) := by
  let X := PhysicalFlightMarks.input n m M C δ Y
  have hh : clockMap M (k+2*M) e G (lastMark G X e k) =
      endpoint (base G) (ScaledHornProjection.scaled X) e k M := by
    funext s
    rw [clockMap,first_shift,SecondTransitChart.physical,ofReal_natCast]
    rfl
  refine ⟨g.data,he,?_,?_,?_⟩
  · rw [hh]
    exact SecondTransitChart.incoming (g.ports.markings g.data g.fits) b he hk
  · intro s hs
    rw [first_shift]
    exact ball_subset_ball g.fits (centered.mpr (b.offset he hk hs))
  intro s hs j
  dsimp only
  rw [point_eq,first_shift]
  exact power_bound g b he hk hM hn hi hr hs j

end LeanLibrary.TerminalHeightTransfer
