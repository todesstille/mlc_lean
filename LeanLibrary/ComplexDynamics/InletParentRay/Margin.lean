module

public import LeanLibrary.ComplexDynamics.InletRayIdentity.Result

/-! Realize the unshifted periodic dynamical ray across the phase slab. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletParentRay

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

open LeanLibrary.InletReversal

open LeanLibrary.InletRayBranch

open LeanLibrary.DynamicalRays LeanLibrary.HighRayLevels LeanLibrary.UpperRayContinuity
open LeanLibrary.ExternalEscape LeanLibrary.ParameterRays LeanLibrary.RayExceptions
open LeanLibrary.PeriodicDirections LeanLibrary.RayDescent LeanLibrary.FlightClock
variable {c₀ x₀ y₀ : ℂ → ℂ} {b₁ : ℂ} {q : ℕ}

open LeanLibrary.InletRayIdentity

open LeanLibrary.PrimaryFlightWindow
variable {W₀ : ℂ → ℝ → ℂ}

/-- Eight spare short periods keep the intermediate lift above the
critical equipotential even for independently diverging q and k. -/
theorem margin {y : ℂ} (ht : startHeight n M ≤ t)
    (hi : i+η = (M+k)*(n+1)) (hη : η ≤ 1) (hk : 8 ≤ k)
    (hd : j ≤ n+1)
    (hf : (quadraticMap c)^[i+m] c = (quadraticMap c)^[j] y)
    (hy : potential c y ≤ 2^(n+1)) :
    potential c 0 < t / 2^((k-8)*(n+1)) := by
  let q := n+1
  have he : 2^(i+m+1) * potential c 0 = 2^j * potential c y := by
    rw [← quadratic_height,← quadratic_height,iterate_add_apply,iterate_one,
      show quadraticMap c 0 = c by simp [quadraticMap],hf]
  have h₁ : 2^(i+m+1) * potential c 0 ≤ 2^(2*q) := by
    rw [he,two_mul,pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hd) hy
      (Polynomial.dynamicalGreen_nonneg (by simp) _) (by positivity)
  have hn : (M+3)*q+(k-8)*q+2*q < i+m+1 := by
    change i+η = (M+k)*q at hi
    rw [Nat.add_mul] at hi
    rw [show k*q = (k-8)*q+8*q by rw [← Nat.add_mul,Nat.sub_add_cancel hk]] at hi
    rw [Nat.add_mul M 3]
    unfold q at *
    omega
  have hs : startHeight n M = (1:ℝ)/2^((M+3)*q) := by
    rw [startHeight,factor,mul_comm (n+1),one_div]
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right ht (by positivity))
  rw [hs,div_div]
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (2:ℝ)^(2*q))
  rw [mul_one,mul_comm (potential c 0),← mul_assoc,← pow_add (2:ℝ) ((M+3)*q),← pow_add]
  have hh : (2:ℝ)^(2*q+((M+3)*q+(k-8)*q)) < 2^(i+m+1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  rcases (Polynomial.dynamicalGreen_nonneg (by simp) (0:ℂ) :
    0 ≤ potential c 0).eq_or_lt with hz|hz
  · change 0 = potential c 0 at hz
    rw [← hz,mul_zero];positivity
  exact (mul_lt_mul_of_pos_right hh hz).trans_le h₁

end LeanLibrary.InletParentRay
