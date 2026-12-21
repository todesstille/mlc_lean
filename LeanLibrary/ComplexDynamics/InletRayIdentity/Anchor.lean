module

public import LeanLibrary.ComplexDynamics.InletRayIdentity.Matches

/-! InletRayIdentity — Anchor. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.InletRayIdentity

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

/-- The anchor only has to merge with the critical orbit early enough.
The difference of the two merge times is read from the Green function. -/
theorem anchored {d b I J H : ℕ} (ht : 0 < t) (hv : periodicDirection q v)
    (hi : i+η = J*q) (hj : j*q ≤ i)
    (hc : parameterRay (squareIter η v) (t / 2^i) = c)
    (hh : I = m + j*q + H) (hd : d ≤ H)
    (hf : (quadraticMap c)^[d] x = (quadraticMap c)^[b] c)
    (he : (quadraticMap c)^[I] x = (quadraticMap c)^[m] (upperRay c v t)) :
    (quadraticMap c)^[H] x = upperRay c v (t / 2^(j*q)) := by
  have hu := (iterated_direction hv η).1
  have hp : 0 < t / 2^i := by positivity
  have hr := critical_on_ray hu hp
  rw [hc] at hr
  have h₀ : potential c c = t / 2^i := by
    have hb := upper_height hu hr.1
    rwa [hr.2] at hb
  have ht' := hr.1.trans_le (div_le_self ht.le (one_le_pow₀ (by norm_num)))
  have hg := congrArg (potential c) he
  rw [quadratic_height,quadratic_height,upper_height hv.1 ht'] at hg
  have h₁ := congrArg (potential c) hf
  rw [quadratic_height,quadratic_height,h₀] at h₁
  have h₂ : (2:ℝ)^(d+m+i)*t = 2^(I+b)*t := by
    calc
      _ = 2^i * (2^d * (2^m * t)) := by rw [pow_add,pow_add];ring
      _ = 2^i * (2^I * (2^b * (t/2^i))) := by rw [← hg,← h₁];ring
      _ = _ := by rw [pow_add];field_simp
  have h₃ := (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
    (mul_right_cancel₀ ht.ne' h₂)
  have heq : (quadraticMap c)^[H] x = (quadraticMap c)^[i-j*q] c := by
    rw [show H = H-d+d by omega,iterate_add_apply,hf,← iterate_add_apply]
    rw [show H-d+b = i-j*q by omega]
  have h₄ := upper_iterate hu hr.1 (i-j*q)
  have hs : squareIter (i-j*q) (squareIter η v) = v := by
    rw [← power_add,show i-j*q+η = (J-j)*q by rw [Nat.sub_mul];omega,loop hv]
  have hy : (2:ℝ)^(i-j*q)*(t/2^i) = t/2^(j*q) := by
    apply mul_right_cancel₀ (by positivity : (2:ℝ)^(j*q) ≠ 0)
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hj,mul_div_cancel₀ _ (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  rw [hr.2,hs,hy] at h₄
  exact heq.trans h₄

end LeanLibrary.InletRayIdentity
