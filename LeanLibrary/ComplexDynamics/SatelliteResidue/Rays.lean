module

public import LeanLibrary.ComplexDynamics.ForwardSatelliteTime.Result

/-! Determine the exact critical time from the two characteristic directions. -/

@[expose] public section
noncomputable section

namespace LeanLibrary.SatelliteResidue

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

theorem compare_angles {c : ℂ} (hv : periodicDirection q v)
    (hu : periodicDirection q u) (ht : 0 < t) (ha : parameterRay u t = c)
    (hh : potential c 0 < h) (he : (quadraticMap c)^[d] c =
      (quadraticMap c)^[m] (upperRay c v h)) :
    squareIter d u = squareIter m v := by
  have hc := critical_on_ray hu.1 ht
  rw [ha] at hc
  have hx := upper_iterate hu.1 hc.1 d
  rw [hc.2,he,upper_iterate hv.1 hh] at hx
  have hp : 0 ≤ potential c 0 := Polynomial.dynamicalGreen_nonneg (by simp) _
  exact (RayClock.separate (iterated_direction hu d).1 (iterated_direction hv m).1
    (hc.1.trans_le (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))))
    (hh.trans_le (le_mul_of_one_le_left (hp.trans hh.le) (one_le_pow₀ (by norm_num))))
    hx.symm).1

theorem resolve (hv : exactDirection q v) (hq : 0 < q)
    (he : squareIter d (squareIter η v) = squareIter m v)
    (hl : (M+N)*q+m < d+η+q) (hr : d+η < (M+N)*q+m+q) :
    d+η = (M+N)*q+m := by
  have hg (j : ℕ) : squareIter (j*q) v = v := by
    induction j with
    | zero => simp [squareIter]
    | succ i ih => rw [Nat.succ_mul,power_add,hv.1.2,ih]
  have hc : squareIter (d+η) v = squareIter ((M+N)*q+m) v := by
    rw [power_add,he,add_comm ((M+N)*q),power_add,hg]
  rcases le_total (d+η) ((M+N)*q+m) with h|h
  · exact clock_order hq hv hc h hl
  exact (clock_order hq hv hc.symm h hr).symm

theorem first_edge (hn : 0 < n) :
    exactDirection (n+1) (label id 1 n) := by
  simpa [label] using exact_sides (show 1 < n+1 by omega)
    (show firstAngle (n+1) ∈ ({firstAngle (n+1),2*firstAngle (n+1)} : Set ℝ)
      from mem_insert _ _)

theorem shift (hn : 0 < n) (hu : u ∈ parameterAccess (plane n (-1))) :
    ∃ η : ℕ, η ≤ 1 ∧ u = squareIter η (label id 1 n) := by
  rw [PrimaryRayTails.root_eq] at hu
  obtain ⟨x,hx,rfl⟩ := vertex_access (by omega) hu
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact ⟨0,by omega,by simp [squareIter,label]⟩
  refine ⟨1,by omega,?_⟩
  simp [label,← angle_power,angleAfter]

end LeanLibrary.SatelliteResidue
