module

public import LeanLibrary.ComplexDynamics.SecondPhysicalWindow.Green

/-! SecondPhysicalWindow — Offset. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SecondPhysicalWindow

open Function Set Filter Metric Topology Complex
open LeanLibrary.PhysicalFlightMarks LeanLibrary.ScaledHornProjection
open LeanLibrary.MovingFlightMarks LeanLibrary.FlightSelection
open LeanLibrary.FullTurnLift LeanLibrary.LiftedHorn LeanLibrary.OuterBridge
open LeanLibrary.RayClock LeanLibrary.TerminalParameters LeanLibrary.ParameterHeight
open LeanLibrary.GreenContinuity LeanLibrary.ExternalPotential LeanLibrary.ReturnHeights
open LeanLibrary.DynamicalRays LeanLibrary.ParameterRays LeanLibrary.UpperRayContinuity
open LeanLibrary.HighRayLevels LeanLibrary.RayExceptions
variable {n l m M N k : ℕ} {C δ h ρ K D R B t : ℝ} {Y G : ℂ → ℂ → ℂ} {v u e : ℂ}

open LeanLibrary.RootPetal LeanLibrary.HyperbolicComponents
open LeanLibrary.LavaursFibers LeanLibrary.ReturningHalfPlane
variable {S : Set ℂ} {c f g : ℂ → ℂ}

open LeanLibrary.OrbitClockIdentity

open LeanLibrary.LogarithmicRotation LeanLibrary.LiftedFamily LeanLibrary.CriticalShot
open LeanLibrary.FlightClock LeanLibrary.TurnQuotient
variable {s z : ℂ} {F : ℕ → ℝ → ℂ → ℂ}

open LeanLibrary.SatelliteTimeBound
variable {x w y : ℂ}

open LeanLibrary.ForwardSatelliteTime

open LeanLibrary.ExternalEscape LeanLibrary.PeriodicDirections LeanLibrary.PrimaryRayPeriod
open LeanLibrary.UnitFractionOrbit LeanLibrary.RayDescent LeanLibrary.SuccessiveCharts
open LeanLibrary.TunedRayProximity LeanLibrary.PeriodicParameterPair
variable {i j q d η : ℕ} {a : ℝ}

open LeanLibrary.FiniteRayCuts LeanLibrary.CharacteristicGap

open LeanLibrary.SatelliteResidue

open LeanLibrary.PrimaryFlightWindow

variable {p r : ℕ}

theorem iterate_offset
    (hn : 0 < n) (hi : i+η = p*(n+1)+m) (y : ℝ) :
    squareIter i (direction (2^η*firstAngle (n+1)+y)) =
      direction (2^m*firstAngle (n+1)+2^i*y) := by
  let v := direction (firstAngle (n+1))
  have hv : periodicDirection (n+1) v :=
    (exact_sides (by omega) (mem_insert _ _)).1
  have hh (j : ℕ) : squareIter (j*(n+1)) v = v := by
    induction j with
    | zero => simp [squareIter]
    | succ j ih => rw [Nat.succ_mul,power_add,hv.2,ih]
  have hg : squareIter (i+η) v = squareIter m v := by
    rw [hi,add_comm,power_add,hh]
  rw [← angle_power,angleAfter,mul_add,← mul_assoc,← pow_add]
  have h₀ (a b : ℝ) : direction (a+b) = direction a * direction b := by
    unfold direction
    rw [ofReal_add,neg_add,add_mul,Complex.exp_add]
  rw [h₀,h₀ ((2:ℝ)^m*firstAngle (n+1)),← angleAfter,angle_power,
    show (2:ℝ)^m*firstAngle (n+1) = angleAfter m (firstAngle (n+1)) from rfl,angle_power]
  exact congrArg (· * direction (2^i*y)) hg

theorem travel {c : ℂ} {y : ℝ} (hn : 0 < n) (hi : i+η = p*(n+1)+m)
    (ht : 0 < t) (ha : parameterRay (direction (2^η*firstAngle (n+1)+y)) t = c) :
    potential c 0 < 2^i * t ∧ (quadraticMap c)^[i] c =
      upperRay c (direction (2^m*firstAngle (n+1)+2^i*y)) (2^i*t) := by
  have hc := critical_on_ray (direction_norm _) ht
    (u := direction (2^η*firstAngle (n+1)+y))
  rw [ha] at hc
  refine ⟨hc.1.trans_le (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))),?_⟩
  have hh := upper_iterate (direction_norm (2^η*firstAngle (n+1)+y)) hc.1 i
  rw [hc.2,iterate_offset hn hi] at hh
  exact hh

end LeanLibrary.SecondPhysicalWindow
