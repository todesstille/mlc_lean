module

public import LeanLibrary.ComplexDynamics.InletHeightGap.Result

/-! From attraction at the terminal section to a two-period height bound. -/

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

variable {p₀ : ℕ}

def terminal (n p₀ M : ℕ) (Y : ℂ → ℂ → ℂ) (e : ℂ) (u₀ : ℂ → ℂ) (s : ℂ) :=
  row n Y (TerminalHeightTransfer.first p₀ e (TerminalHeightTransfer.center M s))
    (ReturningHalfPlane.sheet (u₀ s))

/-- Keep the reverse Green inequality as well as all of the properties
of the original patch. -/
structure Strong (n l M p₀ : ℕ) (C δ : ℝ) (Y G : ℂ → ℂ → ℂ)
    (e : ℂ) (u₀ : ℂ → ℂ) : Prop extends Patch n l M p₀ C δ Y G e u₀ where
  lower : ∀ s ∈ disc M,
    let c := point (n+1) p₀ e (TerminalHeightTransfer.center M s)
    2^(p₀*(n+1))*parameterHeight c ≤ 2^((M+2)*(n+1))*potential c (terminal n p₀ M Y e u₀ s)

theorem lower (hc : Clocked n m M C δ Y G M R e k i) (hi : i+η = (M+k)*(n+1))
    (hη : η ≤ 1) (hm : R+m ≤ n+1) (hs : s ∈ disc M) :
    let a := phase e k s
    let x := finalPoint n m M C δ Y G e k s
    2^((k+2*M)*(n+1))*parameterHeight (plane n a) ≤
      2^((M+2)*(n+1))*potential (plane n a) x := by
  intro a x
  obtain ⟨d,h₀,hd⟩ := hc
  have he : 2^(i+m)*parameterHeight (plane n a) = 2^d * potential (plane n a) x := by
    rw [parameterHeight,← quadratic_height,← quadratic_height]
    exact congrArg (potential (plane n a)) (hd s hs)
  have hl : d ≤ n+1 := by exact_mod_cast h₀.le.trans hm
  have h₁ : (k+2*M)*(n+1) ≤ (M+1)*(n+1)+(i+m) := by
    rw [show (k+2*M)*(n+1) = M*(n+1)+(M+k)*(n+1) by ring,Nat.add_mul M 1]
    simp only [one_mul];omega
  have h₂ : (M+1)*(n+1)+d ≤ (M+2)*(n+1) := by
    rw [show (M+2)*(n+1) = (M+1)*(n+1)+(n+1) by ring];omega
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h₁)
    (show 0 ≤ parameterHeight (plane n a) from Polynomial.dynamicalGreen_nonneg (by simp) _)).trans
  rw [pow_add,mul_assoc,he,← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h₂)
    (Polynomial.dynamicalGreen_nonneg (by simp) _)

end LeanLibrary.DoublePassageDelay
