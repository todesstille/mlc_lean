module

public import LeanLibrary.ComplexDynamics.InletCalibration.Result

/-! A second long passage suppresses the physical Green function. -/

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

/-- A terminal-sheet height bound forces a long delay already at
entry. The logarithm of the starting mark is paid for only once. -/
theorem delay {c x y : ℂ} {q r i j k : ℕ} {u z : ℝ}
    (ht : |(r:ℝ) - ↑(k*q)| ≤ L) (hz : z+L ≤ q)
    (hu : 1 < u) (he : z+i = u+j+(r:ℝ))
    (hf : (quadraticMap c)^[i] x = (quadraticMap c)^[j] y)
    (hy : potential c y ≤ 2^q) :
    2^(k*q) * potential c x ≤ 2^(2*q) := by
  have ha : k*q+j ≤ i+q := by
    have hh := (abs_le.mp ht).1
    exact_mod_cast (show (↑(k*q):ℝ)+j ≤ i+q by linarith)
  have hc : (2:ℝ)^i * potential c x = 2^j * potential c y := by
    rw [← quadratic_height,← quadratic_height,hf]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^j)
  rw [← mul_assoc,← pow_add,add_comm]
  calc
    _ ≤ 2^(i+q) * potential c x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha)
          (Polynomial.dynamicalGreen_nonneg (by simp) _)
    _ = 2^j * potential c y * 2^q := by rw [← hc,pow_add];ring
    _ ≤ 2^j * 2^(2*q) := by
      rw [two_mul,pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (by positivity)) (by positivity)

theorem suppression (hw : InletCalibration.Window n l M k C δ K L Y G e u₀ r')
    (hs : s ∈ disc M)
    (hx : Reading n l C Y (phase e k s) x z)
    (hz : z.re+L ≤ n+1)
    (hi : readout G (phase e k s) (turn z) ∈ inlet K M)
    (hb : ∀ a ∈ ball (-1:ℂ) δ, ∀ b : ℂ, 1 < b.re → b.re < 2 →
      potential (plane n a) (row n Y a b) ≤ 2^(n+1)) :
    2^(k*(n+1)) * potential (plane n (phase e k s)) x ≤ 2^(2*(n+1)) := by
  obtain ⟨hl,_,i,j,hd,hf⟩ := hw.match_reading _ hs _ _ hx hi
  have hu := hw.chart.member _ hs
  rw [first_shift] at hu
  obtain ⟨ha,hb',_⟩ := read_sheet (hw.arrival _ hs _ hi).1
  apply delay hw.cost (by push_cast;exact hz) hl hd hf
  exact hb _ hu _ ha hb'

end LeanLibrary.InletHeightGap
